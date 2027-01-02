module

public import ProverX64V3Clmul.Runtime.Ghost.Lift
public import Bridge.ProverAsm.Statement.Prove
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.QuietKit
import Elf.X64.Sym.AccFrame
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# What a function's proof may take of its run (x86-64)

One proof of a function serves two runs: the sequential run of the program, and the ghost run of a claim (`ClaimStep`), which
`ghost_alloc` turns into the claim's confined walk. `RunCfg` is such a run: a step relation `tr`, a runtime `rt`, and the bytes that a step may read and
write in a memory. `RunCfg.Ok` is all that a proof takes of it:

- `run`: a run of instructions that stays in the bytes `Rd` and `Wr` of its first memory is a run under `tr` (`walkE`, `At2.walkE`);
- the bytes that are among `Rd` and `Wr` in each memory: the caller's own (`RB`, `WB`), the stack (`Stk`), the live blocks, the GOT slots;
- the C library's contracts under `tr`, with the callee's stack in `Stk`.

`Rd` and `Wr` depend on the memory because a claim may read more bytes after it has seen a shared value published.

`seq_ok`: the program's own run, from the contracts of the runtime. `claim_ok`: a claim's ghost run.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcX64.Sym.Cfg (SpecR)
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **A run that a function's proof is about.** -/
structure RunCfg where
  tr : MachineState → (MachineState → Prop) → Prop
  rt : Runtime
  Rd : DataMem → BitVec 64 → Prop
  Wr : DataMem → BitVec 64 → Prop
  RB : BitVec 64 → Prop
  WB : BitVec 64 → Prop
  Stk : BitVec 64 → Prop
  /-- The states at which a function may stop instead of returning. -/
  Stp : MachineState → Prop
  /-- Bytes of live blocks that the run may only read: those of a value that several claims share, once it is published. -/
  Frozen : DataMem → BitVec 64 → Prop := fun _ _ ↦ False

namespace RunCfg

/-- The callee's `S` bytes of stack, with its return address, are the run's stack. -/
def OnStk (E : RunCfg) (S : Nat) (m : MachineData) : Prop := ∀ q, scratchRet m S q → E.Stk q

/-- **A contract with `S` bytes of stack** under the run `E`. -/
def Fn (E : RunCfg) (S : Nat) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  SpecR E.tr entry (fun m ↦ P m ∧ E.OnStk S m) Q

/-- **A contract whose run may stop** (`E.Stp`) under the run `E`. -/
def SpecStop [Host] (E : RunCfg) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually E.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ E.Stp st) ⟨m, entry⟩

/-- **What a proof may take of the run `E`** (see the module's docstring). -/
structure Ok [Host] (E : RunCfg) : Prop where
  stop : ∀ st, AtAllocFailure st → AbortStop st ∧ Host.refuses → E.Stp st
  run : ∀ s P, Eventually (step1Acc (E.Rd s.data.dmem) (E.Wr s.data.dmem) Host.exe) P s → Eventually E.tr P s
  own : ∀ d q, E.RB q → E.Rd d q
  ownW : ∀ d q, E.WB q → E.Wr d q
  stk : ∀ d q, E.Stk q → E.Rd d q ∧ E.Wr d q
  live : ∀ σ d, E.rt.Inv σ d → LiveApart σ d → ∀ q, InWords σ.live q → E.Rd d q ∧ (¬ E.Frozen d q → E.Wr d q)
  got : ∀ d, ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → ∀ q, InRange (gotAddr l) 8 q → E.Rd d q
  malloc : ∀ S, E.rt.budget ≤ S → ∀ σ, E.Fn S (Kraken.label! "malloc")
    (fun m ↦ RtPre E.rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m)
    (fun m m' ↦ (∃ σ', Allocated E.rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧ m'.df = false)
  calloc : ∀ S, E.rt.budget ≤ S → ∀ σ, E.Fn S (Kraken.label! "calloc")
    (fun m ↦ RtPre E.rt S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ CallRule m)
    (fun m m' ↦ CallocPost E.rt S σ m m' Host.refuses ∧ m'.df = false)
  realloc : ∀ S, E.rt.budget ≤ S → ∀ σ n0, E.Fn S (Kraken.label! "realloc")
    (fun m ↦ RtPre E.rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rsi).toNat ∧ CallRule m ∧ ∀ q, InRange (reg m .rdi) n0 q → ¬ E.Frozen m.dmem q)
    (fun m m' ↦ let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost E.rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ Host.refuses) ∨
        (q ≠ 0 ∧ RtPostRel E.rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false)
  free : ∀ S, E.rt.budget ≤ S → ∀ σ n, E.Fn S (Kraken.label! "free")
    (fun m ↦ RtPre E.rt S σ m ∧ (reg m .rdi, n) ∈ σ.live ∧ (∀ i < n, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧ CallRule m ∧
      ∀ q, InRange (reg m .rdi) n q → ¬ E.Frozen m.dmem q)
    (fun m m' ↦ FreePost E.rt S σ n m m' ∧ m'.df = false)
  memcpy : ∀ S, E.rt.budget ≤ S → E.Fn S (Kraken.label! "memcpy")
    (fun m ↦ (MemcpyPre m ∧ StackOk m S ∧ DataRule E.rt (CopyMem S m) m) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)
  memmove : ∀ S, E.rt.budget ≤ S → E.Fn S (Kraken.label! "memmove")
    (fun m ↦ (MemmovePre S m ∧ DataRule E.rt (CopyMem S m) m) ∧ (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q → E.Rd m.dmem q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemmovePost m m' ∧ m'.df = false)
  memset : ∀ S, E.rt.budget ≤ S → E.Fn S (Kraken.label! "memset")
    (fun m ↦ (MemsetPre m ∧ StackOk m S ∧ DataRule E.rt (CopyMem S m) m) ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → E.Wr m.dmem q)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)

/-- **The run's memory never loses a byte**: true of a claim's ghost run, not of the program's, whose library may unmap its pages. A proof for claims only may
take it. -/
structure Full (E : RunCfg) : Prop where
  kept : ∀ {σ σ' : RtState} {d d' : DataMem} {G : BitVec 64 → Prop}, E.rt.Inv σ d → E.rt.Inv σ' d' → LiveApart σ' d' →
    (∀ q, G q → InWords σ.live q) → KeptOff (fun q ↦ σ.own q ∨ G q) d d' → Kept d d'

end RunCfg

/-- **A claim's ghost run** (`ClaimStep`), with the bytes `X` that it may not use, and the shared blocks `H` that it may only read. -/
def claimCfgX [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W X : BitVec 64 → Prop) (H : List (BitVec 64 × Nat)) (m : MachineData) : RunCfg where
  tr := ClaimStep rt S tb R W X H m
  rt := ghostRt rt S tb R W X m
  Rd := GRd S R W m
  Wr := GWr S W H m
  Frozen := fun _ q ↦ InWords H q
  RB := fun q ↦ R q ∨ W q
  WB := W
  Stk := scratchRet m S
  Stp := AtAllocFailure

/-- A claim's ghost run with no such bytes and no shared block. -/
abbrev claimCfg [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) : RunCfg :=
  claimCfgX rt S tb R W (fun _ ↦ False) [] m

/-- **The program's own run.** -/
def seqCfg [Host] (rt : Runtime) : RunCfg where
  tr := step1 Host.exe
  rt := rt
  Rd := fun _ _ ↦ True
  Wr := fun _ _ ↦ True
  RB := fun _ ↦ True
  WB := fun _ ↦ True
  Stk := fun _ ↦ True
  Stp := AtAllocFailure

/-- The program's own run, a function of which may stop at any stop entry. -/
def seqStopCfg [Host] (rt : Runtime) : RunCfg := { seqCfg rt with Stp := AtStop }

end

public section

variable [Host] {E : RunCfg}

/-- **A walk under the run `E`**, from a state that `S` describes in `env`, `env`'s regions within `Rd` and the writable ones within `Wr`. -/
theorem walkE (hE : E.Ok) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env} (hp : NativeRustcX64.Placed code k) {i : Nat}
    {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {st : MachineState}
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, E.Rd st.data.dmem (b + BitVec.ofNat 64 i))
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
theorem At2.walkE (hE : E.Ok) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hp : NativeRustcX64.Placed code k) (hA : At2 k m0 fsz Out H A P g st rel)
    (hin : A.In (E.Rd st.data.dmem) (E.Wr st.data.dmem) g) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually E.tr R st') lv) : Eventually E.tr R st :=
  ProverAsm.Runtime.walkE hE hp hw hA.wf hret (hin.rd _ _) (hin.wr _ _) hA.pc hA.m cont

open Sym.Cfg in
/-- **`At2.callS` under any step relation**: a call leaf whose callee's run may stop. -/
theorem At2.callSR {tr : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {S : SState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually tr (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel ∨ Stp st2) st1 :=
  call_leafSR hpc hspec hPc (fun _ hpc2 hsp2 hq =>
    .done _ (.inl (At2.call_result hA hm hi hok hpc2 hsp2 hq hB))) fun _ h => .done _ (.inr h)

/-- A run with more stops. -/
theorem RunCfg.Ok.withStp (h : E.Ok) {Stp : MachineState → Prop} (hs : ∀ st, AtAllocFailure st → Stp st) : ({ E with Stp := Stp } : RunCfg).Ok :=
  { h with stop := fun st h' _ ↦ hs st h' }

/-- **A run with its stop set named**: any set that contains the failed allocations. -/
theorem RunCfg.Ok.stopAt (h : E.Ok) {Stp : MachineState → Prop} (hs : ∀ st, AtAllocFailure st → AbortStop st ∧ Host.refuses → Stp st) :
    ({ E with Stp := Stp } : RunCfg).Ok :=
  { h with stop := hs }

/-- **The program's own run** is one, by the runtime's contracts at each stack from the budget on. -/
theorem seq_ok {rt : Runtime} (hm : ∀ S, rt.budget ≤ S → MallocSpec rt S) (hc : ∀ S, rt.budget ≤ S → CallocSpec rt S)
    (hr : ∀ S, rt.budget ≤ S → ReallocSpec rt S) (hf : ∀ S, rt.budget ≤ S → FreeSpec rt S) (hcp : ∀ S, rt.budget ≤ S → MemcpySpec rt S)
    (hmv : ∀ S, rt.budget ≤ S → MemmoveSpec rt S) (hms : ∀ S, rt.budget ≤ S → MemsetSpec rt S) : (seqCfg rt).Ok where
  stop _ h _ := h
  run _ _ h := h.step1
  own _ _ _ := trivial
  ownW _ _ _ := trivial
  stk _ _ _ := ⟨trivial, trivial⟩
  live _ _ _ _ _ _ := ⟨trivial, fun _ ↦ trivial⟩
  got _ _ _ _ _ _ := trivial
  malloc S hS σ m h := hm S hS σ m h.1
  calloc S hS σ m h := hc S hS σ m h.1
  realloc S hS σ n0 m h := hr S hS σ n0 m ⟨h.1.1, h.1.2.1, (h.1.1.2.2.1.2.2 _ h.1.2.1).1, (h.1.1.2.2.1.2.2 _ h.1.2.1).2.1, h.1.2.2.1,
    h.1.2.2.2.1, h.1.2.2.2.2.1⟩
  free S hS σ n m h := hf S hS σ n m ⟨⟨h.1.1, .inr ⟨h.1.2.1, (h.1.1.2.2.1.2.2 _ h.1.2.1).1, (h.1.1.2.2.1.2.2 _ h.1.2.1).2.1, h.1.2.2.1⟩⟩,
    h.1.2.2.2.1⟩
  memcpy S hS m h := hcp S hS m h.1.1
  memmove S hS m h := hmv S hS m h.1.1
  memset S hS m h := hms S hS m h.1.1

/-- Steps within the claim's bytes leave the marks, so the bytes that the claim may read and write stay the same. -/
private theorem claim_run {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W X : BitVec 64 → Prop} {m : MachineData} {s : MachineState}
    {H : List (BitVec 64 × Nat)}
    {P : MachineState → Prop} (h : Eventually (step1Acc (GRd S R W m s.data.dmem) (GWr S W H m s.data.dmem) Host.exe) P s) :
    Eventually (ClaimStep rt S tb R W X H m) P s := by
  have key : ∀ d₀ s, Eventually (step1Acc (GRd S R W m d₀) (GWr S W H m d₀) Host.exe) P s →
      (∀ q, InHole q → s.data.dmem.get? q = d₀.get? q) → Eventually (ClaimStep rt S tb R W X H m) P s := by
    intro d₀ s h
    induction h with
    | done s hq => exact fun _ ↦ .done _ hq
    | step s mid hs _ ih =>
      intro hd
      have hm : ∀ q, Marked s.data.dmem q ↔ Marked d₀ q := fun q ↦ by
        unfold Marked
        rw [hd _ (mark_at q).1]
      have hR : GRd S R W m s.data.dmem = GRd S R W m d₀ := funext fun q ↦ propext (or_congr .rfl (hm q))
      have hW : GWr S W H m s.data.dmem = GWr S W H m d₀ := funext fun q ↦ propext (and_congr .rfl (or_congr .rfl (or_congr .rfl (and_congr (hm q) .rfl))))
      refine .step _ (fun s' ↦ mid s' ∧ ∀ q, InHole q → s'.data.dmem.get? q = d₀.get? q) (ghost_lift ?_) fun s' h' ↦ ih s' h'.1 h'.2
      rw [hR, hW]
      exact Quiet.allAcc_imp (fun s' h' ↦ ⟨h'.1, fun q hq ↦ (h'.2 q fun hw ↦ hw.1 hq).trans (hd q hq)⟩) (step1Acc_frame hs)
  exact key _ s h fun _ _ ↦ rfl

/-- **A claim's ghost run is one**, its bytes off the hole. -/
theorem claim_ok {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W X : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} {m : MachineData}
    (hh : ∀ q, GBase S R W X m q → ¬ InHole q) : (claimCfgX rt S tb R W X H m).Ok where
  stop _ h _ := h
  run _ _ h := claim_run h
  own _ q h := .inl (h.imp_right .inl)
  ownW _ q h := ⟨hh q (.inl (.inr (.inl h))), .inl h⟩
  stk _ q h := ⟨.inl (.inr (.inr (.inl h))), hh q (.inl (.inr (.inr (.inl h)))), .inr (.inl h)⟩
  live σ d hi _ q hq := by
    have h : GInv S tb R W X m σ d := hi
    exact ⟨.inr (h.marked.mpr hq), fun hf ↦ ⟨fun hq' ↦ ((h.own q).mp (h.hole q hq')).2 hq, .inr (.inr ⟨h.marked.mpr hq, hf⟩)⟩⟩
  got _ l hl hne q hq := .inl (.inr (.inr (.inr (.inl ⟨l, hl, hne, hq⟩))))
  malloc S' hS σ m₁ h := ghost_malloc (rt := rt) hS σ m₁ h
  calloc S' hS σ m₁ h := ghost_calloc (rt := rt) hS σ m₁ h
  realloc S' hS σ n0 m₁ h := ghost_realloc (rt := rt) hS σ n0 m₁ ⟨⟨h.1.1, h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩, h.2,
    notH h.1.1 h.1.2.1 h.1.2.2.2.2.2⟩
  free S' hS σ n m₁ h := ghost_free (rt := rt) hS σ n m₁ ⟨⟨h.1.1, h.1.2.1, h.1.2.2.2.1⟩, h.2, notH h.1.1 h.1.2.1 h.1.2.2.2.2⟩
  memcpy S' hS m₁ h := .step _ _ (.inl (.inr (.inl ⟨S', hS, rfl, h.1.1.1, h.1.1.2.1, .loose h.1.1.2.2.call,
    fun q hq ↦ hq.elim (h.1.2.1 q) fun hq ↦ stk_rd (h.2 q hq), fun q hq ↦ hq.elim (h.1.2.2 q) fun hq ↦
      stk_wr hh (h.2 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))), fun _ h ↦ h⟩))) fun _ h ↦ .done _ h
  memmove S' hS m₁ h := .step _ _ (.inl (.inr (.inr (.inl ⟨S', hS, rfl, h.1.1.1, .loose h.1.1.2.call,
    fun q hq ↦ hq.elim (h.1.2.1 q) fun hq ↦ stk_rd (h.2 q hq), fun q hq ↦ hq.elim (h.1.2.2 q) fun hq ↦
      stk_wr hh (h.2 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))), fun _ h ↦ h⟩)))) fun _ h ↦ .done _ h
  memset S' hS m₁ h := .step _ _ (.inl (.inr (.inr (.inr (.inl ⟨S', hS, rfl, h.1.1.1, h.1.1.2.1, .loose h.1.1.2.2.call,
    fun q hq ↦ stk_rd (h.2 q hq), fun q hq ↦ hq.elim (h.1.2 q) fun hq ↦
      stk_wr hh (h.2 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))), fun _ h ↦ h⟩))))) fun _ h ↦ .done _ h
where
  notH {S' : Nat} {σ : RtState} {m₁ : MachineData} {b : BitVec 64 × Nat} (hp : RtPre (ghostRt rt S tb R W X m) S' σ m₁) (hb : b ∈ σ.live)
      (hf : ∀ q, InRange b.1 b.2 q → ¬ InWords H q) : b ∉ H := fun h ↦
    have hs : InRange b.1 b.2 b.1 := by unfold InRange; rw [BitVec.sub_self]; exact (hp.2.2.1.2.2 b hb).2.2.2.2.1
    hf b.1 hs ⟨b, h, hs⟩
  stk_rd {d : DataMem} {q : BitVec 64} (h : scratchRet m S q) : GRd S R W m d q := .inl (.inr (.inr (.inl h)))
  stk_wr {d : DataMem} {q : BitVec 64} (hh : ∀ q, GBase S R W X m q → ¬ InHole q) (h : scratchRet m S q) : GWr S W H m d q :=
    ⟨hh q (.inl (.inr (.inr (.inl h)))), .inr (.inl h)⟩

/-- **No call takes a byte of a claim's ghost memory away** (`GInv.kept`). -/
theorem claim_full {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W X : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} {m : MachineData} : (claimCfgX rt S tb R W X H m).Full where
  kept h h' hl' hG hk := GInv.kept h h' hl' hG hk

end

#guard_axioms seq_ok
#guard_axioms claim_ok

end ProverAsm.Runtime
