module

public import ProverX64V3Clmul.Runtime.Ghost.CfgDef
public import Elf.X64.Sym.AccFrame
import ProverAsm.Heavy

/-!
# What a function's proof may take of its run (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.Ghost.Cfg` for the program's own run: `RunCfg.Fn`, `RunCfg.Ok`, the walks
under a run (`walkE`, `At2.walkE`) and `seq_ok`, the program's own run from the contracts of the runtime.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcX64.Sym.Cfg (SpecR)
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

namespace RunCfg

/-- **A contract with `S` bytes of stack** under the run `E`. -/
def Fn (E : RunCfg) (S : Nat) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  SpecR E.tr entry (fun m ↦ P m ∧ E.OnStk S m) Q

/-- **What a proof may take of the run `E`** (see the module's docstring). -/
structure Ok [Host] (E : RunCfg) : Prop where
  stop : ∀ st, AtAllocFailure st → E.Stp st
  run : ∀ s P, Eventually (step1Acc (E.Rd s.data.dmem) (E.Wr s.data.dmem) Host.exe) P s → Eventually E.tr P s
  own : ∀ d q, E.RB q → E.Rd d q
  ownW : ∀ d q, E.WB q → E.Wr d q
  stk : ∀ d q, E.Stk q → E.Rd d q ∧ E.Wr d q
  live : ∀ σ d, E.rt.Inv σ d → LiveApart σ d → ∀ q, InWords σ.live q → E.Rd d q ∧ (¬ E.Frozen d q → E.Wr d q)
  got : ∀ d, ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → ∀ q, InRange (gotAddr l) 8 q → E.Rd d q
  malloc : ∀ S, E.rt.budget ≤ S → ∀ σ, E.Fn S (Kraken.label! "malloc")
    (fun m ↦ RtPre E.rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (fun m m' ↦ (∃ σ', Allocated E.rt S σ σ' m m' (reg m' .rax)
      (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)
  calloc : ∀ S, E.rt.budget ≤ S → ∀ σ, E.Fn S (Kraken.label! "calloc")
    (fun m ↦ RtPre E.rt S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ m.df = false)
    (fun m m' ↦ CallocPost E.rt S σ m m' ∧ m'.df = false)
  realloc : ∀ S, E.rt.budget ≤ S → ∀ σ n0, E.Fn S (Kraken.label! "realloc")
    (fun m ↦ RtPre E.rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ (∀ i < n0,
      ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rsi).toNat ∧ m.df = false ∧ ∀ q, InRange (reg m .rdi) n0 q → ¬ E.Frozen m.dmem q)
    (fun m m' ↦ let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost E.rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel E.rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false)
  free : ∀ S, E.rt.budget ≤ S → ∀ σ n, E.Fn S (Kraken.label! "free")
    (fun m ↦ RtPre E.rt S σ m ∧ (reg m .rdi, n) ∈ σ.live ∧ (∀ i < n,
      ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧ m.df = false ∧
      ∀ q, InRange (reg m .rdi) n q → ¬ E.Frozen m.dmem q)
    (fun m m' ↦ FreePost E.rt S σ n m m' ∧ m'.df = false)
  memcpy : ∀ S, E.rt.budget ≤ S → E.Fn S (Kraken.label! "memcpy")
    (fun m ↦ (MemcpyPre m ∧ StackOk m S ∧ m.df = false) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q →
      E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)
  memmove : ∀ S, E.rt.budget ≤ S → E.Fn S (Kraken.label! "memmove")
    (fun m ↦ (MemmovePre S m ∧ m.df = false) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false)
  memset : ∀ S, E.rt.budget ≤ S → E.Fn S (Kraken.label! "memset")
    (fun m ↦ (MemsetPre m ∧ StackOk m S ∧ m.df = false) ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q →
      E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)

end RunCfg

end

public section

variable [Host] {E : RunCfg}

/-- **A walk under the run `E`**, from a state that `S` describes in `env`, `env`'s regions within `Rd` and the writable
ones within `Wr`. -/
theorem walkE (hE : E.Ok) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env}
    (hp : NativeRustcX64.Placed code k) {i : Nat}
    {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {st : MachineState}
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      E.Rd st.data.dmem (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n,
      E.Wr st.data.dmem (b + BitVec.ofNat 64 i))
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually E.tr R st') lv) : Eventually E.tr R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindR (hE.run ⟨d, _⟩ _ (run_reachesAcc hp hw hwf (fun _ h ↦ mem_of_allOf hret h) hm hRd hWr))
    fun st ⟨lf, hlf, h⟩ ↦ mem_of_allOf cont hlf st h

open Sym.Cfg in
/-- **A walk from a cut under the run `E`.** -/
theorem At2.walkE (hE : E.Ok) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
    {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
      {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hp : NativeRustcX64.Placed code k)
      (hA : At2 k m0 fsz Out H A P g st rel)
    (hin : A.In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually E.tr R st') lv) :
      Eventually E.tr R st :=
  ProverAsm.Runtime.walkE hE hp hw hA.wf hret (hin.rd _ _) (hin.wr _ _) hA.pc hA.m cont

/-- A run with more stops. -/
theorem RunCfg.Ok.withStp (h : E.Ok) {Stp : MachineState → Prop} (hs : ∀ st, AtAllocFailure st → Stp st) :
    ({ E with Stp := Stp } : RunCfg).Ok :=
  { h with stop := hs }

/-- **The program's own run** is one, by the runtime's contracts at each stack from the budget on. -/
theorem seq_ok {rt : Runtime} (hm : ∀ S, rt.budget ≤ S → MallocSpec rt S) (hc : ∀ S, rt.budget ≤ S → CallocSpec rt S)
    (hr : ∀ S, rt.budget ≤ S → ReallocSpec rt S) (hf : ∀ S, rt.budget ≤ S → FreeSpec rt S)
      (hcp : ∀ S, rt.budget ≤ S → MemcpySpec S)
    (hmv : ∀ S, rt.budget ≤ S → MemmoveSpec S) (hms : ∀ S, rt.budget ≤ S → MemsetSpec S) : (seqCfg rt).Ok where
  stop _ h := h
  run _ _ h := h.step1
  own _ _ _ := trivial
  ownW _ _ _ := trivial
  stk _ _ _ := ⟨trivial, trivial⟩
  live _ _ _ _ _ _ := ⟨trivial, fun _ ↦ trivial⟩
  got _ _ _ _ _ _ := trivial
  malloc S hS σ m h := hm S hS σ m h.1
  calloc S hS σ m h := hc S hS σ m h.1
  realloc S hS σ n0 m h := hr S hS σ n0 m ⟨h.1.1, h.1.2.1, (h.1.1.2.2.1.2.2 _ h.1.2.1).1,
    (h.1.1.2.2.1.2.2 _ h.1.2.1).2.1, h.1.2.2.1,
    h.1.2.2.2.1, h.1.2.2.2.2.1⟩
  free S hS σ n m h := hf S hS σ n m ⟨⟨h.1.1, .inr ⟨h.1.2.1, (h.1.1.2.2.1.2.2 _ h.1.2.1).1,
    (h.1.1.2.2.1.2.2 _ h.1.2.1).2.1, h.1.2.2.1⟩⟩,
    h.1.2.2.2.1⟩
  memcpy S hS m h := hcp S hS m h.1.1
  memmove S hS m h := hmv S hS m h.1.1
  memset S hS m h := hms S hS m h.1.1

end

#guard_axioms seq_ok

end ProverAsm.Runtime
