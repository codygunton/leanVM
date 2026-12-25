module

public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Contract.Prove.Dispatch
public import ProverX64V3Clmul.Shim.Calls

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
  unmapped at the setup), the dispatcher's cell from `TlsCells` and its line from `StaticsOk`;
- `writes_absorbed`: each byte a dispatch writes besides its stack and the runtime's memory
  (`PoolEnv.Writes`: `TOPOLOGY`, `POOL`, the pool's memory, the scratches, `IN_TASK`) is in the statics' memory, the runtime's or
  unmapped at the entry; `prove_final` (`Shim/Prove.lean`) puts `cpu::prove`'s writes in its frame with it;
- `sm_apart`: the statics' memory `StaticsMem M` is apart from the entry's objects, the runtime's memory and the
  read-only data, as `EntryHyp.sm` asks, from what the end statements take of the image (`EntryImg`).

`IN_TASK`'s byte, which a dispatch inlined in a caller writes (`DispW`), is one of `TlsCells`, in `M` on
both paths (`StaticsOk`'s last conjunct).
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove (PoolEnv)
open NativeRustcX64.Sym (addr_add)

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

/-- **A dispatch's writes are the end frame's**: a byte a dispatch writes in `d` besides its stack, the runtime's
memory and what was unmapped (`PoolEnv.Writes`) is the statics' (`StaticsMem M`: `TOPOLOGY`'s 24 bytes and
`POOL`'s 16 by `topology_static_absorbed` and `pool_static_absorbed`, `IN_TASK`), or, the pool's memory and the scratches as `ready_absorbed` and `init_absorbed`
give them, the statics', the runtime's or unmapped at the entry `m0`. -/
theorem writes_absorbed {E : PoolEnv} {M own : BitVec 64 → Prop} {m0 : MachineData} {d : DataMem}
    (hPool : ∀ q, PoolMem E.pool E.wp E.T d q → M q ∨ own q ∨ (m0.dmem.get? q).isNone)
    (hSc : ∀ q, InRegions (E.sc.regions E.T) q → M q ∨ own q ∨ (m0.dmem.get? q).isNone)
    (hIn : ∀ q, InRange (E.tb + addrOf inTaskDtpoffLabel) 1 q → M q) {p : BitVec 64} (hp : E.Writes d p) :
    StaticsMem M p ∨ own p ∨ (m0.dmem.get? p).isNone := by
  rcases hp with h | h | h | h | h
  · exact .inl (topology_static_absorbed M h)
  · exact .inl (pool_static_absorbed M h)
  · exact (hPool p h).imp_left fun h ↦ Or.inl h
  · exact (hSc p h).imp_left fun h ↦ Or.inl h
  · exact .inl (Or.inl (hIn p h))

/-! ## The statics' memory against the entry's -/

omit [Kraken.Labels] in
/-- An address is a base plus its offset from it. -/
theorem addr_sub (a p : BitVec 64) : a + BitVec.ofNat 64 (p - a).toNat = p := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

omit [Kraken.Labels] in
/-- The one byte from `p` is `p`. -/
theorem inRange_one {p q : BitVec 64} (h : InRange p 1 q) : q = p := by
  unfold InRange at h
  have e := addr_sub p q
  rw [Nat.lt_one_iff.mp h, BitVec.add_zero] at e
  exact e.symm

/-- The read-only and the relocated tables, the image's regions no run writes. -/
abbrev roRegions : List (BitVec 64 × Nat) := tableRegions proverRodata ++ relroRegions proverRelro

theorem ro_image {r : BitVec 64 × Nat} (hr : r ∈ roRegions) : r ∈ imageRegions := by
  rcases List.mem_append.mp hr with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  · exact List.mem_append_left _ (List.mem_append_right _ h)

/-- A relocated table is one of `roRegions`. -/
theorem relro_mem {l : Label} {n : Nat}
    (h : ∃ t ∈ proverRelro, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n) : (addrOf l, n) ∈ roRegions := by
  obtain ⟨t, ht, rfl, rfl⟩ := h
  exact List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Label × List BinaryBridge.RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum)) ht)

/-- A read-only constant the contracts state by its bytes is one of `roRegions`. -/
theorem const_mem {l : Label} {n : Nat} (h : ∃ t ∈ proverConstants, t.1 = l ∧ t.2.length = n) :
    (addrOf l, n) ∈ roRegions := by
  obtain ⟨t, ht, rfl, rfl⟩ := h
  have hm : t ∈ proverRodata := by
    unfold proverRodata
    exact List.mem_eraseDups.mpr (List.mem_flatten.mpr ⟨proverConstants, by
      simp only [List.mem_cons, eq_self, true_or, or_true], ht⟩)
  exact List.mem_append_left _ (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
    ((Kraken.label! t.1).toBitVec, t.2.length)) hm)

/-- The entry's jump table is a relocated table. -/
theorem jt_ro {c : Ctx} : (c.jt, 20) ∈ roRegions := relro_mem (l := ".LJTI32_0") (by decide +kernel)

/-- **The read-only data `start`'s callees read** (`startRo`) are the image's: jump tables and the empty hash table
relocated, the others constants. -/
theorem startRo_ro : ∀ r ∈ startRo, r ∈ roRegions := by
  have h : startRo = [(addrOf ".LJTI11_0", 64), (addrOf ".LJTI18_0", 64), (addrOf ".LJTI18_1", 64),
      (addrOf ".LJTI12_0", 64), (addrOf ".LJTI191_0", 64), (addrOf ".LJTI20_0", 24),
      (addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.199", 256),
      (addrOf ".Lanon.607ba1a7bd7acfc380732952602b524f.15", 32),
      (addrOf ".Lanon.607ba1a7bd7acfc380732952602b524f.14", 16), (addrOf ".LJTI188_0", 24),
      (addrOf ".LJTI188_1", 24), (addrOf ".LCPI5_0", 16), (addrOf ".LCPI22_0", 16), (addrOf ".LCPI18_0", 16)] := rfl
  intro r hr
  rw [h] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact relro_mem (by decide +kernel)
  · exact relro_mem (by decide +kernel)
  · exact relro_mem (by decide +kernel)
  · exact relro_mem (by decide +kernel)
  · exact relro_mem (by decide +kernel)
  · exact relro_mem (by decide +kernel)
  · exact const_mem (by decide +kernel)
  · exact relro_mem (by decide +kernel)
  · exact const_mem (by decide +kernel)
  · exact relro_mem (by decide +kernel)
  · exact relro_mem (by decide +kernel)
  · exact const_mem (by decide +kernel)
  · exact const_mem (by decide +kernel)
  · exact const_mem (by decide +kernel)

omit [Kraken.Labels] in
/-- The input's 192 bytes are among its areas. -/
theorem inp_areas {R : BitVec 64 → Prop} {d : DataMem} {inp : BitVec 64} {x : Input} (h : InputAt R d inp x)
    {p : BitVec 64} (hp : InRange inp 192 p) : R p := by
  obtain ⟨-, -, -, A, pI, pH, pA, pNB, pNL, pS, pE, pV, hall⟩ := h
  have e := addr_sub inp p
  unfold InRange at hp
  generalize (p - inp).toNat = n at hp e
  have hw := hall.2.1.2 (n / 8) (by
    simp only [List.length_append, List.length_cons, List.length_nil, publicInputWords, limbWords]
    omega)
  have hb := hw.2.2 (n % 8) (by
    rw [leBytes, List.length_map, List.length_range]
    omega)
  unfold at' at hb
  rw [addr_add, show 8 * (n / 8) + n % 8 = n by omega, e] at hb
  exact hb

/-- **The statics' memory is apart from the entry's** (`EntryHyp.sm`): for `c.SM` within `StaticsMem M`, from what the
end statements take at the entry (`EntryImg`): the image apart from the call's objects and the runtime (`ImageApart`),
`M` apart from the call's objects, `M` the program's (`StaticsMemSafe`). -/
theorem sm_apart {c : Ctx} {x : Input} {R M : BitVec 64 → Prop} (hSM : ∀ p, c.SM p → StaticsMem M p)
    (hI : ImageApart c.σ₀ c.m0 (frameSize + c.S) 1 R c.buf c.cap)
    (hO : ∀ p, CallObjects c.m0 (frameSize + c.S) 1 R c.buf c.cap p → ¬ M p) (hMS : StaticsMemSafe c.σ₀ M)
    (hin : InputAt R c.m0.dmem c.inp x) : ∀ p, c.SM p → ¬ c.σ₀.own p ∧ GotApart p 1 ∧
      (∀ o ∈ c.objs, ¬ InRange o.1 o.2 p) ∧ ¬ R p ∧ ∀ r ∈ startRo, ¬ InRange r.1 r.2 p := by
  intro p hsm
  have hp := hSM p hsm
  have hobj : ¬ CallObjects c.m0 (frameSize + c.S) 1 R c.buf c.cap p := by
    rcases hp with h | ⟨r, hr, h⟩
    · exact fun ho ↦ hO p ho h
    · exact hI.2.1 p ⟨r, List.mem_append_right _ hr, h⟩
  have hro : ∀ r ∈ roRegions, ¬ InRange r.1 r.2 p := by
    intro r hr h
    rcases hp with hM | ⟨r', hr', h'⟩
    · exact (hMS p hM).2.2 ⟨r, ro_image hr, h⟩
    · rcases List.mem_append.mp hr with h0 | h0
      · exact hI.1.2.1 p ⟨r, h0, h⟩ ⟨r', List.mem_append_right _ hr', h'⟩
      · exact hI.1.2.2.1 p ⟨r, h0, h⟩ ⟨r', hr', h'⟩
  have hrt : ¬ c.σ₀.own p ∧ GotApart p 1 := by
    rcases hp with h | ⟨r, hr, h⟩
    · exact ⟨(hMS p h).1, (hMS p h).2.1⟩
    · obtain ⟨-, -, hg, hn⟩ := hI.1.1 r (List.mem_append_right _ hr)
      refine ⟨?_, fun l hl i hi hq ↦ hg l hl i hi ?_⟩
      · have := (hn _ h).1
        rwa [addr_sub] at this
      · rw [inRange_one hq]
        exact h
  refine ⟨hrt.1, hrt.2, fun o ho h ↦ ?_, fun h ↦ hobj (.inl h), fun r hr ↦ hro r (startRo_ro r hr)⟩
  simp only [Ctx.objs, List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · refine hobj (.inr (.inr (.inr ?_)))
    rw [BitVec.ofNat_add, ← BitVec.sub_sub, Nat.add_comm frameSize c.S]
    exact h
  · exact hobj (.inl (inp_areas hin h))
  · exact hobj (.inr (.inl h))
  · exact hro _ jt_ro h
  · exact hobj (.inr (.inr (.inl (by rw [Nat.one_mul]; exact h))))

end

end ProverX64V3Clmul.Shim
