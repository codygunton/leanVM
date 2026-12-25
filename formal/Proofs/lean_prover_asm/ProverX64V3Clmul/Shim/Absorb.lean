module

public import Bridge.ProverAsm.StatementX64.Image

/-!
# The dispatch's footprint inside the end statements' frame (decision 13 (a))

`Returns` (`Bridge/ProverAsm/Statement/Prove.lean`) lets a run change, besides the output's words and
buffer, the stack, the runtime's memory and memory unmapped at the entry, the program's statics
`StaticsMem M` (`Bridge/ProverAsm/StatementX64/Image.lean`): the statics' own bytes (`proverData`) and the
memory `M` they hold. `cpu::prove`'s dispatches (`execute_once`'s, `prove_execution`'s) write the pool's
memory and the workers' scratches (`DispatchMem`, `Statement/Commit/X64.lean`), and the pool's setup writes
`POOL`'s 16 bytes (`PoolInitSpec`'s `G`, at `execute_once`'s `OnceLock<&Pool>::initialize`). This module
shows that each of these bytes is in the end frame (`EndFrame`):

- `pool_static_absorbed`, `topology_static_absorbed`: `POOL`'s 16 bytes and `TOPOLOGY`'s 24 are statics'
  bytes (`proverData`'s entries);
- `dispatchMem_absorbed`: `DispatchMem` is in the frame when the pool's memory and the scratches at the
  dispatch are the statics', the runtime's or unmapped at the entry (`FromEntry` carries the rest);
- `ready_absorbed`: the pool already set up at the entry (`StaticsOk`'s `PoolReadyCore` disjunct) gives
  `dispatchMem_absorbed`'s premises;
- `init_absorbed`: the pool set up in the run (`StaticsOk`'s `PoolUninit` disjunct, then `PoolInitSpec`)
  gives them: the pool's new memory and the workers' cells from `PoolInitSpec`'s post (the runtime's or
  unmapped at the setup), the dispatcher's cell from `TlsCells` and its line from `StaticsOk`.

`IN_TASK`'s byte, which a dispatch inlined in a caller writes (`DispW`), is one of `TlsCells`, in `M` on
both paths (`StaticsOk`'s last conjunct).
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64

set_option linter.unusedSectionVars false

@[expose] public section

variable [Kraken.Labels]

/-- **The end frame**: the bytes `Returns` lets a run of an entry change, from the entry state `m0` with
`stackSize` bytes of stack, the runtime owning `own` and the statics holding `M` (decision 13 (a)'s write
set `StaticsMem M`). -/
abbrev EndFrame (stackSize unit : Nat) (own M : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat)
    (m0 : MachineData) (p : BitVec 64) : Prop :=
  OutRegion (reg m0 .rsi) buf cap unit p ∨
    InRange (rspOf m0 - BitVec.ofNat 64 stackSize) stackSize p ∨ own p ∨ StaticsMem M p ∨
    (m0.dmem.get? p).isNone

/-- **What a run carries from the entry** (`m0`, the runtime at `σ0`) to a later state (`m`, `σ`) at a
call with `S` bytes of callee stack: the runtime owns only what it owned or what was unmapped at the
entry, no byte unmapped at `m` was mapped at the entry, and the callee's scratch stack is in the entry's
stack. -/
structure FromEntry (S stackSize : Nat) (σ0 σ : RtState) (m0 m : MachineData) : Prop where
  own : ∀ q, σ.own q → σ0.own q ∨ (m0.dmem.get? q).isNone
  unmapped : ∀ q, (m.dmem.get? q).isNone → (m0.dmem.get? q).isNone
  stack : ∀ q, scratch m S q → InRange (rspOf m0 - BitVec.ofNat 64 stackSize) stackSize q

/-! ## The statics' own bytes -/

/-- A static of `proverData` is one of `StaticsMem`'s regions. -/
theorem static_mem_data {l : Label} {n : Nat}
    (h : ∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n) :
    (addrOf l, n) ∈ relroRegions proverData := by
  obtain ⟨t, ht, rfl, rfl⟩ := h
  exact List.mem_map_of_mem (f := fun t : Label × List BinaryBridge.RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum)) ht

theorem pool_data : (addrOf poolLabel, 16) ∈ relroRegions proverData :=
  static_mem_data (by decide +kernel)

theorem topology_data : (addrOf topologyLabel, 24) ∈ relroRegions proverData :=
  static_mem_data (by decide +kernel)

/-- **`POOL`'s 16 bytes are statics' bytes**: `PoolInitSpec`'s write set `G` is in `StaticsMem M`. -/
theorem pool_static_absorbed (M : BitVec 64 → Prop) {p : BitVec 64}
    (hp : InRange (addrOf poolLabel) 16 p) : StaticsMem M p :=
  Or.inr ⟨_, pool_data, hp⟩

/-- **`TOPOLOGY`'s 24 bytes are statics' bytes**: `TopologyInitSpec`'s write set is in `StaticsMem M`. -/
theorem topology_static_absorbed (M : BitVec 64 → Prop) {p : BitVec 64}
    (hp : InRange (addrOf topologyLabel) 24 p) : StaticsMem M p :=
  Or.inr ⟨_, topology_data, hp⟩

/-! ## The dispatch -/

/-- A byte of the statics' memory, of the runtime's or unmapped at the entry is in the end frame. -/
theorem endFrame_of {stackSize unit : Nat} {own M : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    {m0 : MachineData} {p : BitVec 64} (h : M p ∨ own p ∨ (m0.dmem.get? p).isNone) :
    EndFrame stackSize unit own M buf cap m0 p := by
  rcases h with h | h | h
  · exact .inr (.inr (.inr (.inl (Or.inl h))))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

/-- A byte of a worker's scratch (its cell or its lines) is one of the scratches' regions. -/
theorem inRegions_of_inScratch {sc : Scratches} {T i : Nat} (hi : i < T) {p : BitVec 64}
    (h : InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) p) : InRegions (sc.regions T) p := by
  rcases h with h | h
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩

/-- **The dispatch's footprint is in the end frame**: a byte `DispatchMem` lets a dispatch at `m` (the
runtime at `σ`) write is in `EndFrame`, when the pool's memory and the scratches' bytes at the dispatch are
the statics' (`M`), the runtime's or unmapped at the entry. -/
theorem dispatchMem_absorbed {S stackSize unit : Nat} {σ0 σ : RtState} {m0 m : MachineData}
    {M : BitVec 64 → Prop} {pool wp : BitVec 64} {T : Nat} {sc : Scratches} {buf : BitVec 64}
    {cap : Nat} (hE : FromEntry S stackSize σ0 σ m0 m)
    (hPool : ∀ q, PoolMem pool wp T m.dmem q → M q ∨ σ0.own q ∨ (m0.dmem.get? q).isNone)
    (hSc : ∀ q, InRegions (sc.regions T) q → M q ∨ σ0.own q ∨ (m0.dmem.get? q).isNone)
    {p : BitVec 64} (hp : DispatchMem S σ pool wp T sc m p) :
    EndFrame stackSize unit σ0.own M buf cap m0 p := by
  have hown : σ.own p → M p ∨ σ0.own p ∨ (m0.dmem.get? p).isNone := fun h ↦
    (hE.own p h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  rcases hp with h | h | h | h | h
  · exact .inr (.inl (hE.stack p h))
  · exact endFrame_of (hown h)
  · exact endFrame_of (.inr (.inr (hE.unmapped p h)))
  · exact endFrame_of (hPool p h)
  · rcases h with ⟨i, hi, hin⟩ | h | h
    · exact endFrame_of (hSc p (inRegions_of_inScratch hi hin))
    · exact endFrame_of (hown h)
    · exact endFrame_of (.inr (.inr (hE.unmapped p h)))

/-- **The pool set up at the entry** (`StaticsOk`'s `PoolReadyCore` disjunct at `m0`, its pool's memory and
the scratches `sc0` in `M`): at a dispatch whose pool's memory is the entry's (the workers' array and the
parker words unchanged, `DispatchRt`) and whose scratches' bytes are the entry's scratches' or, regrown,
the runtime's or unmapped at the entry, `dispatchMem_absorbed`'s premises hold. -/
theorem ready_absorbed {σ0 : RtState} {m0 m : MachineData} {M : BitVec 64 → Prop} {T : Nat}
    {pool wp : BitVec 64} {sc0 sc : Scratches}
    (hM : ∀ p, PoolMem pool wp T m0.dmem p ∨ InRegions (sc0.regions T) p → M p)
    (hpm : ∀ q, PoolMem pool wp T m.dmem q → PoolMem pool wp T m0.dmem q)
    (hsc : ∀ q, InRegions (sc.regions T) q →
      InRegions (sc0.regions T) q ∨ σ0.own q ∨ (m0.dmem.get? q).isNone) :
    (∀ q, PoolMem pool wp T m.dmem q → M q ∨ σ0.own q ∨ (m0.dmem.get? q).isNone) ∧
      ∀ q, InRegions (sc.regions T) q → M q ∨ σ0.own q ∨ (m0.dmem.get? q).isNone :=
  ⟨fun q h ↦ .inl (hM q (.inl (hpm q h))),
    fun q h ↦ (hsc q h).elim (fun h ↦ .inl (hM q (.inr h))) Or.inr⟩

/-- **The pool set up in the run** (`StaticsOk`'s `PoolUninit` disjunct at `m0`: the dispatcher's
thread-local cells `TlsCells` and its line `line0` in `M`). `PoolInitSpec` runs from `m1` (the runtime at
`σ1`, carried from the entry by `FromEntry`) to `m1'`, with the pool at `p`, its workers at `wp` and the
workers' blocks of thread-local storage `tbs`; its post gives the pool's memory and the workers' cells
`i ≥ 1` as the runtime's or unmapped at `m1`. A dispatch at `m` whose scratches `sc` are the dispatcher's
(worker `0`, its block `tb`) and the new workers', whose pool's memory is the setup's, and whose lines are
the dispatcher's `line0` or regrown from the runtime's or unmapped memory, meets `dispatchMem_absorbed`'s
premises. -/
theorem init_absorbed {S stackSize : Nat} {σ0 σ1 σ1' : RtState} {m0 m1 m1' m : MachineData}
    {M : BitVec 64 → Prop} {tb cell : BitVec 64} {off T : Nat} {line0 : BitVec 64 × Nat}
    {p wp : BitVec 64} {tbs : Nat → BitVec 64} {sc : Scratches}
    (hT : ∀ q, TlsCells tb cell off q → M q)
    (hL : ∀ q, InRange (lineBlock line0).1 (lineBlock line0).2 q → M q)
    (hE1 : FromEntry S stackSize σ0 σ1 m0 m1)
    (hPI : ∀ q, PoolMem p wp T m1'.dmem q → (σ1.own q ∨ (m1.dmem.get? q).isNone) ∧ ¬ σ1'.own q ∧
      ¬ scratchRet m1 S q)
    (hWF : WorkersFresh S σ1 σ1' p wp T tbs off m1 m1')
    (htb0 : sc.tbs 0 = tb) (htbs : ∀ i, 0 < i → i < T → sc.tbs i = tbs i) (hoff : sc.off = off)
    (hpm : ∀ q, PoolMem p wp T m.dmem q → PoolMem p wp T m1'.dmem q)
    (hlines : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
      (i = 0 ∧ InRange (lineBlock line0).1 (lineBlock line0).2 q) ∨ σ0.own q ∨
        (m0.dmem.get? q).isNone) :
    (∀ q, PoolMem p wp T m.dmem q → M q ∨ σ0.own q ∨ (m0.dmem.get? q).isNone) ∧
      ∀ q, InRegions (sc.regions T) q → M q ∨ σ0.own q ∨ (m0.dmem.get? q).isNone := by
  have back : ∀ q, σ1.own q ∨ (m1.dmem.get? q).isNone → σ0.own q ∨ (m0.dmem.get? q).isNone :=
    fun q h ↦ h.elim (hE1.own q) fun h ↦ .inr (hE1.unmapped q h)
  refine ⟨fun q hq ↦ .inr (back q (hPI q (hpm q hq)).1), ?_⟩
  rintro q ⟨r, hr, hin⟩
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hiT := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · refine .inl (hT q (Or.inl ?_))
      rw [← htb0, ← hoff]
      exact hin
    · have hc := (hWF i hpos hiT).2 q (by rw [← htbs i hpos hiT, ← hoff]; exact hin)
      exact .inr (back q hc.1)
  · rcases List.mem_singleton.mp hr with rfl
    rcases hlines i hiT q hin with ⟨-, h⟩ | h | h
    · exact .inl (hL q h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end

end ProverX64V3Clmul.Shim
