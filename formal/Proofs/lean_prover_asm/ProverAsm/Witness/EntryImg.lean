module

public import ProverAsm.Witness.EntryImg.Rodata
public import ProverAsm.Witness.EntryImg.Relro
public import ProverAsm.Witness.EntryImg.Hold

/-!
# The entries' image premise holds (`EntryImg`)

`EntryImg` (`Bridge.ProverAsm.StatementX64.Image`) is the end statements' premise on the loaded image, the
statics and the live heap at a call of an entry. This module builds one process state on which all of it holds,
with every clause, the dispatcher's thread-local cells off the live heap (`TlsCells`, user decision 13 (a)) among
them, so the premise is not vacuous (`entryImg_sat`), and a second one with a live heap block
(`entryImg_live`), so that `TlsCells`' clause and the stack's are met by a nonempty live heap too.

The labels (`labelsI`) put:
- every read-only table (`proverRodata`) at `0x1000000` (tables may share bytes: `ImageSectionsApart` asks only
  the sections to be apart), the relocated tables (`proverRelro`) at `0x2000000`;
- the statics (`proverData`) `0x400` bytes apart from `0x2100000`, the `tls_index`es (`tlsIndexSyms`) 16 bytes
  apart from `0x2200000`;
- `IN_TASK`'s and `KEYS`' `@DTPOFF` at `0x60` and `0x80` of the dispatcher's block of thread-local storage at
  `0x3000000`, whose `SCRATCH` is at `@DTPOFF` `0` and `WORKER_ID` at `0x40`;
- the runtime's GOT slots 8 bytes apart from `0x4000000`; every other label at `0x1000000`.

The memory holds zeros over the read-only and relocated windows and the `tls_index`es, each static's initial
bytes (a relocated word as zeros), and the thread-local block: an empty `SCRATCH` (state byte `1`, as `.tdata`
holds it), `WORKER_ID`, `IN_TASK` and `KEYS` zero. The runtime owns nothing; the statics are as the image holds
them (`POOL` uninitialized, `TABLES` not built, `TABLE` fresh, no panic); the call's output struct is at
`0x5000000`, its buffer empty, its stack the return address at `0x6000000`; the live blocks are any in
`[0x7000000, 0x8000000)`.

The labels, the tables' places and the memory are in `EntryImg/`: one module per group of facts, each kernel check
small (`Labels`, `Ro*` and `Rodata`, `Relro`, `Data`, `Hold`).
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge XmssAsm.Witness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 ProverAsm.Statement.TranscriptTier ProverAsm.Witness.Commit

/-! ## Addresses -/

/-- The bytes `[a, a + n)` of a literal `a` that do not wrap are an interval. -/
theorem inRange_lit {a n : Nat} {p : BitVec 64} (ha : a + n < 2 ^ 64) (h : InRange (BitVec.ofNat 64 a) n p) :
    a ≤ p.toNat ∧ p.toNat < a + n := by
  have e : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Sym.inRange_iff (by omega), e] at h
  exact h

/-- A region inside a held one is mapped. -/
theorem mapped_window {d : DataMem} {a r : BitVec 64} {bs : List UInt8} {n : Nat} (h : HoldsAt d a bs)
    (h1 : a.toNat ≤ r.toNat) (h2 : r.toNat + n ≤ a.toNat + bs.length) : Mapped d r n := by
  have hr : r = a + BitVec.ofNat 64 (r.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [Sym.toNat_add_ofNat _ _ (by have := r.isLt; omega)]
    omega
  rw [hr]
  exact mapped_at h _ n (by omega)

/-- Bytes below the GOT slots hold none of them. -/
theorem gotApart_below {a : BitVec 64} {n : Nat} (h : a.toNat + n ≤ 0x4000000) : GotApart a n := by
  intro l hl i hi hin
  obtain ⟨g1, g2⟩ := got_at l hl
  rw [Sym.inRange_iff (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- A word of the thread-local block. -/
theorem tlsWord (j n v : Nat) (hj : j + n ≤ 256)
    (hv : ((List.range n).map fun i ↦ (tlsBlock.getD (j + i) 0).toNat * 256 ^ i).sum = v) :
    WordAt dmI (tb0 + BitVec.ofNat 64 j) n v :=
  ⟨mapped_at hold_tb j n (by rw [length_tlsBlock]; exact hj), (wordOf_at hold_tb j n (by rw [length_tlsBlock]; exact hj)).trans hv⟩

/-! ## The image -/

theorem ro_reg : ∀ r ∈ tableRegions proverRodata, r.1.toNat = 0x1000000 ∧ r.2 ≤ 0x1000000 := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  obtain ⟨h1, h2⟩ := rodata_at t ht
  exact ⟨by change (addrOf t.1).toNat = _; rw [h1]; rfl, h2⟩

theorem rel_reg : ∀ r ∈ relroRegions proverRelro, r.1.toNat = 0x2000000 ∧ r.2 ≤ 0x100000 := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  obtain ⟨h1, h2⟩ := relro_at t ht
  exact ⟨by change (addrOf t.1).toNat = _; rw [h1]; rfl, h2⟩

theorem dat_reg : ∀ r ∈ relroRegions proverData,
    0x2100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x2104000 ∧ Mapped dmI r.1 r.2 := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  obtain ⟨h1, h2⟩ := data_at t ht
  exact ⟨h1, h2, mapped_of (hold_data ht) _ (by rw [length_initBytes])⟩

theorem tls_reg : ∀ r ∈ tlsIndexRegions (tlsIndexSyms.map addrOf),
    0x2200000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x2200090 := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  exact tls_at l hl

/-- Every region of the image is in `[0x1000000, 0x2200090)` and mapped. -/
theorem img_reg {r : BitVec 64 × Nat} (hr : r ∈ imageRegions) :
    0x1000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x2200090 ∧ Mapped dmI r.1 r.2 := by
  simp only [imageRegions, List.mem_append] at hr
  rcases hr with ((h | h) | h) | h
  · obtain ⟨h1, h2⟩ := tls_reg r h
    exact ⟨by omega, h2, mapped_window hold_tls (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat, List.length_replicate]; omega)⟩
  · obtain ⟨h1, h2⟩ := ro_reg r h
    exact ⟨by omega, by omega, mapped_window hold_ro (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat, List.length_replicate]; omega)⟩
  · obtain ⟨h1, h2⟩ := rel_reg r h
    exact ⟨by omega, by omega, mapped_window hold_rel (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat, List.length_replicate]; omega)⟩
  · obtain ⟨h1, h2, h3⟩ := dat_reg r h
    exact ⟨by omega, by omega, h3⟩

/-- A byte of the image is in `[0x1000000, 0x2200090)`. -/
theorem img_window {p : BitVec 64} (h : InRegions imageRegions p) : 0x1000000 ≤ p.toNat ∧ p.toNat < 0x2200090 := by
  obtain ⟨r, hr, hp⟩ := h
  obtain ⟨h1, h2, -⟩ := img_reg hr
  rw [Sym.inRange_iff (by omega)] at hp
  omega

theorem sectionsApart : ImageSectionsApart := by
  refine ⟨fun p hp hq ↦ ?_, fun p hp hq ↦ ?_, data_disjoint, fun p hp hq ↦ ?_⟩
  · obtain ⟨r, hr, hpr⟩ := hp
    obtain ⟨a1, a2⟩ := ro_reg r hr
    rw [Sym.inRange_iff (by omega)] at hpr
    obtain ⟨r', hr', hpr'⟩ := hq
    rcases List.mem_append.1 hr' with h | h
    · obtain ⟨b1, b2⟩ := rel_reg r' h
      rw [Sym.inRange_iff (by omega)] at hpr'
      omega
    · obtain ⟨b1, b2, -⟩ := dat_reg r' h
      rw [Sym.inRange_iff (by omega)] at hpr'
      omega
  · obtain ⟨r, hr, hpr⟩ := hp
    obtain ⟨a1, a2⟩ := rel_reg r hr
    rw [Sym.inRange_iff (by omega)] at hpr
    obtain ⟨r', hr', hpr'⟩ := hq
    obtain ⟨b1, b2, -⟩ := dat_reg r' hr'
    rw [Sym.inRange_iff (by omega)] at hpr'
    omega
  · obtain ⟨r, hr, hpr⟩ := hp
    obtain ⟨a1, a2⟩ := tls_reg r hr
    rw [Sym.inRange_iff (by omega)] at hpr
    obtain ⟨r', hr', hpr'⟩ := hq
    obtain ⟨b1, b2, -⟩ := dat_reg r' hr'
    rw [Sym.inRange_iff (by omega)] at hpr'
    omega

/-- The runtime: owning nothing, its live blocks `lv`. -/
abbrev σI (lv : List (BitVec 64 × Nat)) : RtState := ⟨fun _ ↦ False, lv⟩

/-- Live blocks in `[0x7000000, 0x8000000)`. -/
abbrev LvOk (lv : List (BitVec 64 × Nat)) : Prop :=
  ∀ b ∈ lv, 0x7000000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x8000000

/-- A byte of a live block is in `[0x7000000, 0x8000000)`. -/
theorem live_window {lv : List (BitVec 64 × Nat)} (hlv : LvOk lv) {p : BitVec 64}
    (h : ∃ b ∈ lv, InRange b.1 b.2 p) : 0x7000000 ≤ p.toNat ∧ p.toNat < 0x8000000 := by
  obtain ⟨b, hb, hp⟩ := h
  obtain ⟨b1, b2⟩ := hlv b hb
  rw [Sym.inRange_iff (by omega)] at hp
  omega

theorem imageSafe {lv : List (BitVec 64 × Nat)} (hlv : LvOk lv) : ImageSafe (σI lv) dmI := by
  refine ⟨fun r hr ↦ ?_, sectionsApart⟩
  obtain ⟨h1, h2, hm⟩ := img_reg hr
  refine ⟨hm, (by unfold NoWrap; omega), gotApart_below (by omega), fun i hi ↦ ⟨fun h ↦ h, fun b hb hin ↦ ?_⟩⟩
  have := live_window hlv ⟨b, hb, hin⟩
  rw [Sym.toNat_add_ofNat _ _ (by omega)] at this
  omega

/-! ## The statics -/

theorem gPowTables {lv : List (BitVec 64 × Nat)} : Build.X64.GPowTablesAt (σI lv) dmI := by
  have ha : (addrOf Build.X64.gPowTablesLabel).toNat + 56 ≤ 2 ^ 64 ∧
      (addrOf Build.X64.gPowTablesLabel).toNat % 8 = 0 := by decide +kernel
  unfold Build.X64.GPowTablesAt Build.X64.GPowTablesMem
  dsimp only
  exact ⟨fun _ _ h ↦ h, mapped_of hold_tables 56 (by simp), ha.1, ha.2, .inl tables_word⟩

/-- The empty scratch. -/
abbrev lineI : BitVec 64 × Nat := (BitVec.ofNat 64 0x40, 0)

theorem scratchAt : ScratchAt dmI (scratchCell tb0 0) lineI := by
  have e : ∀ j, scratchCell tb0 0 + BitVec.ofNat 64 j = tb0 + BitVec.ofNat 64 j := fun j ↦ by
    simp only [scratchCell, BitVec.add_zero]
  have e0 : scratchCell tb0 0 = tb0 + BitVec.ofNat 64 0 := rfl
  unfold ScratchAt
  refine ⟨?_, ?_, ?_, ⟨0, ?_, le_refl _⟩, ⟨1, ?_, .inr rfl⟩, by decide, by unfold NoWrap; decide,
    fun i hi ↦ absurd hi (by simp), ?_, by rw [e0]; unfold NoWrap; decide⟩
  · rw [e0]; exact tlsWord 0 8 0 (by decide) (by decide)
  · rw [e 8]; exact tlsWord 8 8 0 (by decide) (by decide)
  · rw [e 16]; exact tlsWord 16 8 0x40 (by decide) (by decide)
  · rw [e 24]; exact tlsWord 24 8 0 (by decide) (by decide)
  · rw [e 32]; exact tlsWord 32 1 1 (by decide) (by decide)
  · rw [e0]; exact mapped_at hold_tb 0 40 (by rw [length_tlsBlock]; decide)

theorem tlsScratch {lv : List (BitVec 64 × Nat)} :
    TlsScratch (σI lv) 1 (fun _ ↦ tb0) 0 (fun _ ↦ lineI) dmI := by
  intro i hi
  refine ⟨scratchAt, fun h ↦ (Nat.lt_irrefl 0 h).elim, fun j hj hij ↦ absurd (by omega) hij,
    fun p _ ↦ ⟨fun h ↦ h, fun h ↦ ?_⟩⟩
  simp only [lineBlock, lineBytes, Nat.mul_zero] at h
  unfold InRange at h
  omega

/-- The dispatcher's thread-local cells are in `[0x3000000, 0x3000100)`. -/
theorem tlsCells_window {p : BitVec 64} (h : TlsCells tb0 cell0 0 p) :
    0x3000000 ≤ p.toNat ∧ p.toNat < 0x3000100 := by
  unfold TlsCells keysCell scratchCell at h
  rw [inTask_at, keys_at] at h
  simp only [cell0, tb0, ← BitVec.ofNat_add] at h
  rcases h with h | h | h | h
  · have := inRange_lit (by decide) h; simp only [scratchCellBytes] at this; omega
  · have := inRange_lit (by decide) h; omega
  · have := inRange_lit (by decide) h; omega
  · have := inRange_lit (by decide) h; simp only [keysBytes] at this; omega

theorem staticsOk {lv : List (BitVec 64 × Nat)} :
    StaticsOk (σI lv) tb0 cell0 0 (TlsCells tb0 cell0 0) dmI := by
  unfold StaticsOk
  refine ⟨.inl (fresh_of (by decide +kernel)),
    .inl ⟨⟨3, ⟨mapped_at hold_pool 8 4 (by decide), (wordOf_at hold_pool 8 4 (by decide)).trans (by decide)⟩,
        by decide⟩, fresh_of (by decide +kernel), tlsWord 0x40 8 0 (by decide) (by decide), lineI, tlsScratch,
      fun p h ↦ ?_⟩,
    gPowTables, fun p h ↦ ?_, .inl (fresh_of (by decide +kernel)),
    ⟨mapped_of hold_panic 8 (by decide), (wordOf_base hold_panic 8 (by decide)).trans (by decide)⟩,
    by rw [inTask_at]; exact tlsWord 0x60 1 0 (by decide) (by decide),
    by unfold keysCell; rw [keys_at]; exact mapped_at hold_tb 0x80 24 (by rw [length_tlsBlock]; decide),
    by unfold keysCell NoWrap; rw [keys_at]; decide,
    fun p h ↦ h⟩
  · simp only [lineBlock, lineBytes, Nat.mul_zero] at h
    unfold InRange at h
    omega
  · rw [gPowBlocks_dm] at h
    obtain ⟨r, hr, -⟩ := h
    simp at hr

/-! ## The call -/

/-- The entry state: RSI the output's struct at `0x5000000`, RSP `0x6000000`, the memory `dmI`. -/
def mI : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rsp0, rsi := UInt64.ofBitVec rsi0 }, dmem := dmI }

/-- The call's objects (no input area, an empty buffer at `0`, no stack below RSP) are in
`[0x5000000, 0x6000008)`. -/
theorem callObj_window {p : BitVec 64} (h : CallObjects mI 0 1 (fun _ ↦ False) 0 0 p) :
    0x5000000 ≤ p.toNat ∧ p.toNat < 0x6000008 := by
  rcases h with h | h | h | h
  · exact h.elim
  · have e : reg mI .rsi = rsi0 := rfl
    rw [e] at h
    have := inRange_lit (by decide) h
    omega
  · unfold InRange at h
    omega
  · have e : rspOf mI - BitVec.ofNat 64 0 = rsp0 := by decide
    rw [e] at h
    have := inRange_lit (by decide) h
    omega

/-- **The entries' image premise holds** at `mI` with the labels `labelsI`, the runtime owning nothing with the
live blocks `lv` (any in `[0x7000000, 0x8000000)`), the statics' memory the dispatcher's thread-local cells. -/
theorem entryImg_of {lv : List (BitVec 64 × Nat)} (hlv : LvOk lv) :
    EntryImg tb0 cell0 0 (TlsCells tb0 cell0 0) (fun p ↦ ∃ b ∈ lv, InRange b.1 b.2 p) 0 1 (fun _ ↦ False) 0 0
      (σI lv) mI := by
  unfold EntryImg ImageApart StaticsMemSafe
  refine ⟨⟨imageSafe hlv, fun p hp hc ↦ ?_⟩, staticsOk, fun p hc hM ↦ ?_,
    fun p hM ↦ ⟨fun h ↦ h, gotApart_below ?_, fun hi ↦ ?_⟩, fun b hb p hp ↦ ⟨b, hb, hp⟩, fun p hs hL ↦ ?_,
    fun p hT hL ↦ ?_⟩
  · have := img_window hp
    have := callObj_window hc
    omega
  · have := tlsCells_window hM
    have := callObj_window hc
    omega
  · have := tlsCells_window hM
    omega
  · have := tlsCells_window hM
    have := img_window hi
    omega
  · have := live_window hlv hL
    have e : rspOf mI - BitVec.ofNat 64 0 = rsp0 := by decide
    rw [e] at hs
    have := inRange_lit (by decide) hs
    omega
  · have := live_window hlv hL
    have := tlsCells_window hT
    omega

/-- **`EntryImg` is satisfiable**: for some labels, thread-local block, statics' memory, live heap, call and
runtime state, every clause holds at once. -/
theorem entryImg_sat : ∃ (L : Kraken.Labels) (tb cell : BitVec 64) (off : Nat) (M Lv : BitVec 64 → Prop)
    (stackSize unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (σ : RtState) (m : MachineData),
    @EntryImg L tb cell off M Lv stackSize unit R buf cap σ m :=
  ⟨labelsI, _, _, _, _, _, _, _, _, _, _, _, _, entryImg_of (lv := []) (by simp)⟩

/-- **`EntryImg` with a live heap block**: one 64-byte block at `0x7000000`, the live heap's bytes `Lv` its bytes,
which `EntryImg` keeps off the stack and the thread-local cells. -/
theorem entryImg_live :
    EntryImg tb0 cell0 0 (TlsCells tb0 cell0 0)
      (fun p ↦ ∃ b ∈ [(BitVec.ofNat 64 0x7000000, 64)], InRange b.1 b.2 p) 0 1 (fun _ ↦ False) 0 0
      (σI [(BitVec.ofNat 64 0x7000000, 64)]) mI :=
  entryImg_of (by decide)

#guard_axioms entryImg_sat
#guard_axioms entryImg_live

end ProverAsm.Witness.EntryImg

end
