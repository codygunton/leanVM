module

public import ProverX64V3Clmul.Runtime.Ghost.Acc
public import ProverAsm.Runtime.X64.ClaimEnds
import ProverAsm.Heavy

/-!
# A function that allocates, in any run (x86-64)

- `RunCfg.Heap`: what a function that calls `malloc`, `posix_memalign` and `free` takes of its run: the run's steps and bytes (`RunCfg.Acc`) and the three
  contracts, with no shared block. `heap_seq`: the program's own run. `heap_claim`: a claim's ghost run.
- `FailAt`: the run is back from a call that failed, and its code alone runs on to the call's named exit. `FailAt.seq` is that run on the machine.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `posix_memalign`, which writes its result's word on the run's stack. -/
def PosixMemalignFn [Host] (E : RunCfg) (rt : Runtime) (S : Nat) (σ : RtState) : Prop :=
  E.Fn S (Kraken.label! "posix_memalign") (fun m ↦ (PosixMemalignPre rt S σ m ∧ CallRule m) ∧ ∀ q, InRange (reg m .rdi) 8 q → E.Stk q)
    (fun m m' ↦ PosixMemalignBack rt S σ m m' ∧ m'.df = false)

/-- `SpecR` form, as a call leaf takes it. -/
theorem PosixMemalignFn.spec [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {σ : RtState} (h : PosixMemalignFn E rt S σ) :
    SpecR E.tr (Kraken.label! "posix_memalign")
      (fun m ↦ ((PosixMemalignPre rt S σ m ∧ CallRule m) ∧ ∀ q, InRange (reg m .rdi) 8 q → E.Stk q) ∧ E.OnStk S m)
      (fun m m' ↦ PosixMemalignBack rt S σ m m' ∧ m'.df = false) := h

/-- **What a function that allocates takes of its run `E`**, the runtime's functions with `S` bytes of stack. -/
structure RunCfg.Heap [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop where
  acc : E.Acc
  rtE : rt = E.rt
  thaw : ∀ d q, ¬ E.Frozen d q
  malloc : ∀ σ, MallocFn E rt S σ
  memalign : ∀ σ, PosixMemalignFn E rt S σ
  free : ∀ σ n, FreeFn E rt S σ n

/-- **The run is back from the failed call of `s`**, and its code alone, within the run's bytes, goes on to the call's named exit. -/
structure FailAt [Host] (E : RunCfg) (s : LibSite) (st : MachineState) : Prop where
  pc : st.pc = s.ret
  fails : s.fails (reg st.data .rax)
  run : Eventually (step1Acc (E.Rd st.data.dmem) (E.Wr st.data.dmem) Host.exe) s.exit st

end

public section

variable [Host] {E : RunCfg} {rt : Runtime} {S : Nat}

theorem FailAt.seq {s : LibSite} {st : MachineState} (h : FailAt (seqCfg rt) s st) : Eventually (step1 Host.exe) s.exit st := h.run.step1

/-- **A live block's bytes are the run's.** -/
theorem RunCfg.Heap.live_in (h : E.Heap rt S) {σ : RtState} {d : DataMem} (hi : rt.Inv σ d) (hl : LiveApart σ d) {a : BitVec 64} {n : Nat}
    (hb : (a, n) ∈ σ.live) {i : Nat} (hn : i < n) : E.Rd d (a + BitVec.ofNat 64 i) ∧ E.Wr d (a + BitVec.ofNat 64 i) :=
  (h.acc.live σ d (h.rtE ▸ hi) hl _ ⟨_, hb, inRange_at _ hn⟩).imp_right fun hw ↦ hw (h.thaw _ _)

/-- **A GOT slot's bytes are read.** -/
theorem RunCfg.Heap.got_in (h : E.Heap rt S) {l : Label} (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr") (d : DataMem) {i : Nat} (hi : i < 8) :
    E.Rd d (gotAddr l + BitVec.ofNat 64 i) := h.acc.got d l hl hne _ (inRange_at _ hi)

/-- **The program's own run.** -/
theorem heap_seq (hm : MallocSpec rt S) (hpm : PosixMemalignSpec rt S) (hf : FreeSpec rt S) : (seqCfg rt).Heap rt S where
  acc := seqCfg_acc rt
  rtE := rfl
  thaw _ _ h := h
  malloc σ m h := hm σ m h.1
  memalign σ m h := (hpm σ m h.1.1).mono fun st h ↦ ⟨h.1, h.2.1, by
    obtain ⟨⟨σ', h', hh⟩, hdf⟩ := h.2.2
    refine ⟨⟨σ', ?_⟩, hdf⟩
    rcases h' with ⟨h0, q, hr, hn, hw, hd, ha, hl⟩ | ⟨h0, hr, hl⟩
    · exact ⟨hr, hn, .inl ⟨h0, q, hw, hd, (hr.2.2.1.2.2 (q, _) (hl ▸ List.mem_cons_self)).2.2.1, ha, hl⟩, hh⟩
    · exact ⟨⟨hr.1, hr.2.1, hr.2.2.1, fun q hq ↦ hr.2.2.2.1 q fun h ↦ hq (h.imp_right (.imp_right (.imp_left False.elim))),
        fun q hq ↦ (hr.2.2.2.2.1 q hq).imp_right (.imp_right False.elim), hr.2.2.2.2.2⟩,
        fun q hq ↦ (hr.2.2.2.2.1 q hq).imp_right fun h ↦ h.resolve_right id, .inr ⟨h0, hl⟩, hh⟩⟩
  free σ n m h := hf σ n m ⟨freePre_live h.1.1 h.1.2.1 h.1.2.2.1, h.1.2.2.2.1⟩

/-- **A claim's ghost run.** -/
theorem heap_claim {rt : Runtime} {S S' : Nat} (hS : rt.budget ≤ S') {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
    (hh : ∀ q, GBase S R W (fun _ ↦ False) m q → ¬ InHole q) :
    (claimCfg rt S tb R W m).Heap (ghostRt rt S tb R W (fun _ ↦ False) m) S' :=
  have hE := claim_ok (rt := rt) (tb := tb) (H := []) hh
  { acc := hE.acc
    rtE := rfl
    thaw := fun _ _ ⟨_, h, _⟩ ↦ nomatch h
    malloc := hE.mallocFn hS
    memalign := fun σ m₁ h ↦ ghost_posix_memalign hS σ m₁ ⟨h.1.1, h.2, h.1.2⟩
    free := hE.freeFn hS }

end

end ProverAsm.Runtime
