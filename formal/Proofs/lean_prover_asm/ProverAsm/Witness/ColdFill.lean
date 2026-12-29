module

public import ProverAsm.Witness.ColdFillState
public import ProverAsm.Witness.ColdHost
public import ProverAsm.Layout.TableFill.ColdEntry
public import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Heavy

/-!
# The premises of a fill in a process with no pool hold together

`cold_fill_entry`: at one state, the entry of `SET`'s fill in the memory `dC`, `Entry` and `ColdFill` hold together: two
threads are detected, no pool
is set up, and the fill has two tasks. This is on each host with the facts of `HostFacts`, for each stack of at most
`0x1000000` bytes, so also for the stacks that `cold_fills_spec` asks for (`cold_stack`).

This says nothing of the other premises of `cold_fills_spec`: the placed code and the contracts of the C library, of
`drain` and of the pool's setup.
-/

namespace ProverAsm.Witness.ColdFill

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Layout ProverAsm.Layout.TableFill
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (w)
open ProverAsm.Witness.LayoutBuild (usz_ws wordAt_ws length_ws vecEmpty rowsEmpty trace0)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Tables (TableKind)

attribute [-instance] ProverAsm.Witness.LayoutBuild.labelsB

@[expose] public section

/-- The bytes of the arguments: the context but `filled`, and what it points to. -/
def readC (q : BitVec 64) : Prop :=
  (0x20000000 ≤ q.toNat ∧ q.toNat < 0x20000060) ∨ (0x20000100 ≤ q.toNat ∧ q.toNat < 0x200002C0)

/-- The arguments: no trace row, eight windows of the height `64`. -/
def argsC : FillArgs where
  trace := trace0
  bytecodeCount := #[]
  counts := 0
  mem := ⟨#[], 1⟩
  pages _ := 0
  pagesBuf := 8
  gpow := #[]
  prog := #[]
  inputs := #[]
  height := 64
  windows := (List.range 8).map fun i ↦ (BitVec.ofNat 64 (0x21000000 + 0x1000 * i), 64)
  reads := readC

section
variable [Kraken.Labels] (G C : Label → Nat)

/-- The state at the fill's entry. -/
def mC : MachineData where
  regs := { rsp := 0x40000008, rdi := 0, rsi := 0x20000000, rdx := 0x20000100, rcx := 8 }
  dmem := dC G C

/-- **The call**: `SET`'s fill, one worker, no pool, two threads detected; `B` bytes of stack for the C library, `S` for
the fill. -/
def callC (B S : Nat) : Call where
  rt := wrt B
  S := S
  σ := σC
  T := 1
  pool := 0
  wp := 0
  cell := tbP + addrOf workerIdDtpoffLabel
  tb := tbP
  sc := ⟨fun _ ↦ tbP, C scratchDtpoffLabel, fun _ ↦ scratchEmpty⟩
  kind := .set
  a := argsC
  m0 := mC G C
  cold := some 2

end

end

public section

section
variable [Kraken.Labels] {G C : Label → Nat} {B S : Nat}

/-! ## The bytes by address -/

theorem stackC (hS : S ≤ 0x1000000) {q : BitVec 64} (h : scratchRet (mC G C) S q) : 0x3F000008 ≤ q.toNat ∧
    q.toNat < 0x40000010 := by
  have e : rspOf (mC G C) - BitVec.ofNat 64 S = BitVec.ofNat 64 (0x40000008 - S) := by
    show 0x40000008#64 - BitVec.ofNat 64 S = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  unfold scratchRet at h
  rw [e] at h
  have := rgN h (by omega)
  omega

/-- The scratch's cell. The line's block is empty. -/
theorem scratch_addr (hF : HostFacts G C) : scratchCell tbP (C scratchDtpoffLabel) = BitVec.ofNat 64
    (0x30000000 + C scratchDtpoffLabel) ∧
    C scratchDtpoffLabel + 40 ≤ 160 :=
  ⟨by rw [scratchCell, ← BitVec.ofNat_add], (hF.cell _ proveImageAll_statics.scratch).2⟩

omit [Kraken.Labels] in
theorem no_line {q : BitVec 64} : ¬ InRange (lineBlock scratchEmpty).1 (lineBlock scratchEmpty).2 q := Nat.not_lt_zero _

theorem scratchC (hF : HostFacts G C) {q : BitVec 64} (h : InScratch (scratchCell tbP (C scratchDtpoffLabel))
    scratchEmpty q) :
    0x30000000 + C scratchDtpoffLabel ≤ q.toNat ∧ q.toNat < 0x30000000 + C scratchDtpoffLabel + 40 := by
  obtain ⟨e, h1⟩ := scratch_addr hF
  rcases h with h | h
  · rw [e] at h
    exact rgN h (by omega)
  · exact absurd h no_line

theorem localC (hF : HostFacts G C) {c : Label × Nat} (hc : c ∈ proveImageAll.locals) {q : BitVec 64}
    (h : InRange (tbP + addrOf c.1) c.2 q) :
    0x30000000 + C c.1 ≤ q.toNat ∧ q.toNat < 0x30000000 + C c.1 + c.2 := by
  have h1 := (hF.cell c hc).2
  rw [cell_addr hF hc] at h
  exact rgN h (by omega)

/-- `WORKER_ID` and `IN_TASK` are off each other and off the scratch's cell. -/
theorem locals_apart (hF : HostFacts G C) :
    (C workerIdDtpoffLabel + 8 ≤ C scratchDtpoffLabel ∨ C scratchDtpoffLabel + 40 ≤ C workerIdDtpoffLabel) ∧
    (C inTaskDtpoffLabel + 1 ≤ C scratchDtpoffLabel ∨ C scratchDtpoffLabel + 40 ≤ C inTaskDtpoffLabel) ∧
    (C inTaskDtpoffLabel + 1 ≤ C workerIdDtpoffLabel ∨ C workerIdDtpoffLabel + 8 ≤ C inTaskDtpoffLabel) := by
  have h := proveImageAll_statics
  have hne : ((inTaskDtpoffLabel, 1) : Label × Nat) ≠ (workerIdDtpoffLabel, 8) := by decide +kernel
  exact ⟨hF.cells _ h.worker _ h.scratch (Ne.symm locals_ne.1), hF.cells _ h.inTask _ h.scratch (Ne.symm locals_ne.2.1),
      hF.cells _ h.inTask _ h.worker hne⟩

/-- A byte of a region off the GOT slots is off them. -/
theorem got_one {a q : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) : GotApart q 1 := fun l hl i hi hx ↦
  h l hl i hi (by rwa [WarmProve.byte_one hx])

/-- **A byte that may be given to the fill**, by its address. -/
theorem usableC (hF : HostFacts G C) (hS : S ≤ 0x1000000) {q : BitVec 64} (hg : GotApart q 1) (h : q.toNat < 0x10000000
    ∨
    (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10080020) ∨ (0x10080030 ≤ q.toNat ∧ q.toNat < 0x10100030) ∨
    (0x20000000 ≤ q.toNat ∧ q.toNat < 0x30000000)) : (callC G C B S).Usable q where
  mapped := dX_some (by omega)
  pool := by
    have hw : ¬ InRange (tbP + addrOf workerIdDtpoffLabel) 8 q := fun hx ↦ by
      have := localC hF proveImageAll_statics.worker hx
      omega
    have h1 : ¬ 2 ≤ 1 := by decide
    rintro (⟨h2, -⟩ | hx | ⟨i, -, ⟨h2, -⟩ | hx⟩ | ⟨h2, -⟩)
    · exact h1 h2
    · exact hw hx
    · exact h1 h2
    · exact hw hx
    · exact h1 h2
  off := ⟨fun ho ↦ by have := own_iff.1 ho; omega, hg, fun i _ hx ↦ by have := scratchC hF hx; omega⟩
  stack hx := by have := stackC hS hx; omega

/-! ## The arguments -/

omit [Kraken.Labels] in
theorem arg_pad : ∀ i < 64, (argWs.flatMap w).getD (384 + i) 0 = 0 := by decide +kernel

omit [Kraken.Labels] in
theorem pad_zero : ∀ i < 64, (TableKind.set.padding.toList.flatMap K.toBytes).getD i 0 = 0 := by decide

/-- The fill's context, in each memory that agrees on the arguments' bytes. -/
theorem ctxC {d : DataMem} (hd : ∀ q, readC q → d.get? q = (dC G C).get? q) :
    FillCtxAt32 d (0x20000000#64) .set argsC :=
    by
  have hc : BytesAt d (BitVec.ofNat 64 0x20000000) (ctxWs.flatMap w) := fun i hi ↦ by
    have hi' : i < 96 := by
      rw [length_ws, show ctxWs.length = 12 from rfl] at hi
      omega
    have h0 : BytesAt (dC G C) (BitVec.ofNat 64 0x20000000) (ctxWs.flatMap w) := ctx_holds
    exact (hd _ (.inl (by rw [nat_add (by omega)]; omega))).trans (h0 i hi)
  have ha : BytesAt d (BitVec.ofNat 64 0x20000100) (argWs.flatMap w) := fun i hi ↦ by
    have hi' : i < 448 := by
      rw [length_ws, show argWs.length = 56 from rfl] at hi
      omega
    have h0 : BytesAt (dC G C) (BitVec.ofNat 64 0x20000100) (argWs.flatMap w) := arg_holds
    exact (hd _ (.inr (by rw [nat_add (by omega)]; omega))).trans (h0 i hi)
  have hz : ∀ i (h : i < 64), d.get? (0x20000280#64 + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
    have := ha (384 + i) (by rw [length_ws]; show _ < 8 * 56; omega)
    rw [show (0x20000280#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 0x20000100 + BitVec.ofNat 64 (384 + i) by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl, this]
    exact congrArg some ((List.getD_eq_getElem _ 0 _).symm.trans (arg_pad i hi))
  refine ⟨⟨0x20000280#64, ⟨8, usz_ws hc 0 _ (by decide) (by decide) rfl (by decide), usz_ws hc 1 _ (by decide) (by
      decide) (by decide) (by decide),
      usz_ws hc 2 _ (by decide) (by decide) rfl (by decide), Nat.le_refl _, by
          decide, by decide, by decide⟩, ?_, fun i hi ↦ ?_⟩,
    ⟨0x20000180#64, usz_ws hc 3 _ (by decide) (by decide) (by decide) (by decide),
      rowsEmpty _ _ ha 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          unfold NoWrap; decide),
      rowsEmpty _ _ ha 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          unfold NoWrap; decide),
      rowsEmpty _ _ ha 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          unfold NoWrap; decide),
      rowsEmpty _ _ ha 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          unfold NoWrap; decide),
      rowsEmpty _ _ ha 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          unfold NoWrap; decide),
      rowsEmpty _ _ ha 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
          unfold NoWrap; decide),
      ⟨8, ⟨0, usz_ws ha 40 _ (by decide) (by decide) (by decide) (by decide), usz_ws ha 41 _ (by decide) (by decide) (by
          decide) (by decide),
        usz_ws ha 42 _ (by decide) (by decide) (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩,
        fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, usz_ws ha 43 _ (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨0x20000260#64, usz_ws hc 4 _ (by decide) (by decide) (by decide) (by decide), by unfold NoWrap; decide,
      usz_ws ha 47 _ (by decide) (by decide) (by decide) (by decide),
      vecEmpty ha 44 (by decide) (by decide) (by decide) (by decide) (by decide), by
          unfold NoWrap; decide, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ⟨8, usz_ws hc 5 _ (by decide) (by decide) (by decide) (by decide), usz_ws hc 6 _ (by decide) (by decide) (by decide)
        (by decide),
      by unfold NoWrap; decide, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ⟨8, usz_ws hc 7 _ (by decide) (by decide) (by decide) (by decide), usz_ws hc 8 _ (by decide) (by decide) (by decide)
        (by decide),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ⟨8, usz_ws hc 9 _ (by decide) (by decide) (by decide) (by decide), usz_ws hc 10 _ (by decide) (by decide) (by
        decide) (by decide),
      by unfold NoWrap; decide, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    usz_ws hc 11 _ (by decide) (by decide) (by decide) (by decide)⟩
  · unfold NoWrap
    decide
  · have hl : (TableKind.set.padding.toList.flatMap K.toBytes).length = 64 := by decide
    have hi' : i < 64 := by rw [hl] at hi; exact hi
    refine (hz i hi').trans (congrArg some ?_)
    exact ((List.getD_eq_getElem _ 0 _).symm.trans (pad_zero i hi')).symm

omit [Kraken.Labels] in
theorem win_words : ∀ i < 8, argWs.getD (2 * i) 0 = 0x21000000 + 0x1000 * i ∧ argWs.getD (2 * i + 1) 0 = 64 := by decide

/-- The windows' slices. -/
theorem winsC : WindowsAt (dC G C) (0x20000100#64) argsC.windows := fun i hi ↦ by
  have ha : BytesAt (dC G C) (BitVec.ofNat 64 0x20000100) (argWs.flatMap w) := arg_holds
  have hi8 : i < 8 := by simpa [argsC] using hi
  obtain ⟨k1, k2⟩ := win_words i hi8
  have e : argsC.windows[i] = (BitVec.ofNat 64 (0x21000000 + 0x1000 * i), 64) := by simp [argsC]
  suffices H : ∀ x : BitVec 64 × Nat, x = (BitVec.ofNat 64 (0x21000000 + 0x1000 * i), 64) →
      UsizeAt (dC G C) (off (0x20000100#64) (16 * i)) x.1.toNat ∧ UsizeAt (dC G C) (off (0x20000100#64) (16 * i + 8))
          x.2 from H _ e
  rintro _ rfl
  refine ⟨usz_ws ha (2 * i) _ (by show _ < 56; omega) ?_ ((List.getD_eq_getElem _ 0 _).symm.trans
      (k1.trans (nat_ofNat (by omega)).symm))
      (BitVec.isLt _),
    usz_ws ha (2 * i + 1) _ (by show _ < 56; omega) ?_ ((List.getD_eq_getElem _ 0 _).symm.trans k2) (show 64 < 2 ^ 64 by
        decide)⟩
  · unfold Statement.Commit.off
    rw [show 8 * (2 * i) = 16 * i by omega]
  · unfold Statement.Commit.off
    rw [show 8 * (2 * i + 1) = 16 * i + 8 by omega]

/-- What the fill writes, by address. -/
theorem wsC (hF : HostFacts G C) {q : BitVec 64} (h : InRegions (callC G C B S).ws q) :
    (0x20000060 ≤ q.toNat ∧ q.toNat < 0x20000068) ∨
    (0x21000000 ≤ q.toNat ∧ q.toNat < 0x21008000) ∨ (q.toNat = 0x30000000 + C inTaskDtpoffLabel ∧
    InRange (tbP + addrOf inTaskDtpoffLabel) 1 q) := by
  obtain ⟨r, hr, hin⟩ := h
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_range.1 hi
    have := rgN (n := 512) hin (by omega)
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (rgN (A := 0x20000060) (n := 8) hin (by decide))
    · have := localC hF proveImageAll_statics.inTask hin
      dsimp only at this
      exact .inr (.inr ⟨by omega, hin⟩)

/-! ## The image -/

omit [Kraken.Labels] in
theorem inTask_tls : inTaskTlsIndexLabel ∈ proveImageAll.tls := by decide +kernel

omit [Kraken.Labels] in
/-- The fills' tables are of the image. -/
theorem rodata_tables {t : Label × List UInt8} (ht : t ∈ tableFillTables ++ unwrittenCellTables ++
    ProverAsm.Statement.Keccak.keccakFTables) :
    t ∈ proveImageAll.tables := by
  rcases List.mem_append.mp ht with ht | ht
  · refine buildTs_mem ?_
    unfold buildTs buildTables
    simp only [List.mem_append] at ht ⊢
    rcases ht with h | h <;> simp only [h, true_or, or_true]
  · exact keccakFTables_sub ht

omit [Kraken.Labels] in
/-- A slot of a vtable is in the vtable. -/
theorem slot_in {a q : BitVec 64} {k : Nat} (h : InRange (a + BitVec.ofNat 64 k) 8 q) : InRange a (k + 8) q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

theorem linkC (hF : HostFacts G C) : ImageLink proveImageAll tbP :=
  ⟨link_ok hF, (held_apart hF).cellsNoWrap, (held_apart hF).cellsGot, (held_apart hF).cellsOff,
      (held_apart hF).cellsApart, path_ne hF⟩

theorem fileC (hF : HostFacts G C) : FileAt proveImageAll (dC G C) := (loaded hF).file.of_same fun _ hr _ hq ↦
    dC_fixed hF hr hq

/-- What the fill reads: the arguments, or something that the program only reads, or `TABLES`, or its buffers. -/
theorem srcC (hF : HostFacts G C) {q : BitVec 64} (h : (callC G C B S).Src q) :
    readC q ∨ (∃ r ∈ proveImageAll.fixed, InRange r.1 r.2 q) ∨
    InRange (addrOf gPowTablesLabel) 56 q ∨ (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10080020) ∨ (0x10080030 ≤ q.toNat ∧
        q.toNat < 0x10100030) := by
  rcases h with h | ⟨r, hr, h⟩ | h | h | ⟨v, hv, h⟩ | h
  · exact .inl h
  · refine .inr (.inl ⟨r, ?_, h⟩)
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact table_fixed (rodata_tables ht)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).1
      · exact read_fixed (buildVtables_mem initVt_mem.1)
  · exact .inr (.inr (.inl h))
  · obtain ⟨b, hb, hin⟩ := h
    rw [show (callC G C B S).m0.dmem = dC G C from rfl, (tables_at hF).2.2] at hb
    exact .inr (.inr (.inr (live_at hb hin)))
  · refine .inr (.inl ⟨_, read_fixed (buildVtables_mem (jobVt_mem v (List.mem_append_right _ hv))), ?_⟩)
    exact slot_in h
  · exact .inr (.inl ⟨_, tls_fixed inTask_tls, h⟩)

/-- A byte that the fill reads may be given to it, and the fill does not write it. -/
theorem src_ok (hF : HostFacts G C) (hS : S ≤ 0x1000000) {q : BitVec 64} (h : (callC G C B S).Src q) :
    (callC G C B S).Usable q ∧ ¬ InRegions (callC G C B S).ws q := by
  have low : ∀ {r : BitVec 64 × Nat}, r ∈ proveImageAll.fixed ++ proveImageAll.writable → InRange r.1 r.2 q →
      q.toNat < 0x5000000 := fun hr hq ↦ by
    obtain ⟨A, e, h⟩ := region_at hF hr
    rw [e] at hq
    have := rgN hq (by omega)
    omega
  have fin : GotApart q 1 → (q.toNat < 0x5000000 ∨ (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10080020) ∨
      (0x10080030 ≤ q.toNat ∧ q.toNat < 0x10100030) ∨ readC q) → (callC G C B S).Usable q ∧
          ¬ InRegions (callC G C B S).ws q := fun hg h ↦ by
    unfold readC at h
    exact ⟨usableC hF hS hg (by omega), fun hx ↦ by have := wsC hF hx; omega⟩
  have hi : 648 ≤ q.toNat → GotApart q 1 := WarmProve.got_byte hF
  rcases srcC hF h with h | ⟨r, hr, h⟩ | h | h | h
  · exact fin (hi (by unfold readC at h; omega)) (.inr (.inr (.inr h)))
  · exact fin (got_one ((link_ok hF).got r (List.mem_append_left _ hr)) h) (.inl (low (List.mem_append_left _ hr) h))
  · have hm : (addrOf gPowTablesLabel, 56) ∈ proveImageAll.fixed ++ proveImageAll.writable :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, two_statics.2.1, rfl⟩)
    exact fin (got_one ((link_ok hF).got _ hm) h) (.inl (low hm h))
  · exact fin (hi (by omega)) (.inr (.inl h))
  · exact fin (hi (by omega)) (.inr (.inr (.inl h)))

/-! ## The runtime -/

theorem rtC (hF : HostFacts G C) : RtAt (wrt B) σC (dC G C) := by
  obtain ⟨-, -, -, -, ⟨g1, -, g3⟩, -⟩ := rtPre hF
  refine ⟨⟨_, heap_inv⟩, ⟨fun b hb i hi ho ↦ ?_, ?_, fun b hb ↦ ?_⟩, fun l hl ↦ ⟨?_, (g1 l hl).2.1, fun i hi ho ↦ ?_⟩,
    fun b hb ↦ WarmProve.got_off hF fun q hq ↦ ?_, g3⟩
  · have h1 := live_at hb (ProverAsm.Runtime.inRange_add hi)
    have h2 := own_iff.1 ho
    omega
  · show List.Pairwise _ [_, _]
    refine .cons (fun b hb ↦ ?_) (.cons (fun _ h ↦ nomatch h) .nil)
    obtain rfl := List.mem_singleton.1 hb
    unfold Apart
    decide
  · have hb : b = (BitVec.ofNat 64 0x10000020, 0x80000) ∨ b = (BitVec.ofNat 64 0x10080030, 0x80000) :=
      by simpa [σC] using hb
    rcases hb with rfl | rfl
    · exact ⟨dX_mapped (by decide), by unfold NoWrap; decide, by decide, by decide, by decide⟩
    · exact ⟨dX_mapped (by decide), by unfold NoWrap; decide, by decide, by decide, by decide⟩
  · exact ProverAsm.Runtime.WordAt.of_agree (g1 l hl).1 fun i hi ↦ by
      obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
      obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
      have e' : (gotAddr l + BitVec.ofNat 64 i).toNat = G l + i := by rw [e, nat_add (by omega)]
      exact dX_off (by omega) (by omega) (by omega)
  · have h1 := own_iff.1 ho
    obtain ⟨e, h2, h3⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at h1
    omega
  · have := live_at hb hq
    omega

theorem rtPreC (hF : HostFacts G C) (hS : S ≤ 0x1000000) : RtPre (wrt B) S σC (mC G C) := by
  obtain ⟨h1, h2, h3⟩ := rtC (B := B) hF
  refine ⟨⟨Nat.le_trans hS (show 0x1000000 ≤ (0x40000008#64).toNat by decide), show (0x40000008#64).toNat + 8 ≤ 2 ^ 64
      by decide, fun i hi ↦ ?_⟩,
    h1, h2, fun q hq ho ↦ ?_, h3, fun l hl i hi hs ↦ ?_⟩
  · have := stackC hS (G := G) (C := C) (S := S) (ProverAsm.Runtime.inRange_add hi)
    exact dX_some (by omega)
  · have := stackC hS hq
    have := own_iff.1 ho
    omega
  · have := stackC hS hs
    obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

/-! ## The process with no pool -/

theorem _root_.ProverAsm.Contract.Prove.EntryImage.LoaderAt.of_sub {I J : Image} {off : Nat} {m : MachineData}
    (h : LoaderAt J off m) (hs : I.Sub J) : LoaderAt I off m :=
  ⟨fun l hl ↦ h.got l (hs.got hl), fun l hl ↦ h.weak l (hs.weak hl), fun l hl ↦ h.tls l (hs.tls hl), h.scratch, h.cxa⟩

theorem _root_.ProverAsm.Contract.Prove.EntryImage.ImageLink.of_sub {I J : Image} {tb : BitVec 64} (h : ImageLink J tb)
    (hs : I.Sub J) : ImageLink I tb where
  link := h.link.of_sub hs
  cellsNoWrap r hr := h.cellsNoWrap r (hs.cells tb hr)
  cellsGot r hr := h.cellsGot r (hs.cells tb hr)
  cellsOff r hr c hc := h.cellsOff r (hs.all hr) c (hs.cells tb hc)
  cellsApart a ha b hb := h.cellsApart a (hs.locals ha) b (hs.locals hb)
  path := h.path

/-- A region of the image or a thread-local, by address. -/
theorem imageC (hF : HostFacts G C) {q : BitVec 64} (h : InRegions (imageRegions proveImageAll tbP) q) :
    q.toNat < 0x5000000 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := by
  obtain ⟨r, hr, hq⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨A, e, h⟩ := region_at hF hr
    rw [e] at hq
    have := rgN hq (by omega)
    omega
  · obtain ⟨A, e, h1, h2⟩ := cell_at hF hr
    rw [e] at hq
    have := rgN hq (by omega)
    omega

theorem sub_regions {q : BitVec 64} (h : InRegions (imageRegions proveImage tbP) q) :
    InRegions (imageRegions proveImageAll tbP) q := by
  obtain ⟨r, hr, hq⟩ := h
  exact ⟨r, (List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ (prove_sub_all.all h)) (fun h ↦
      List.mem_append_right _ (prove_sub_all.cells _ h)), hq⟩

omit [Kraken.Labels] in
private theorem cold_statics : ∀ o ∈ coldObjs, o ≠ .static (topologyLabel, 24) ∧ o ≠ .static (gPowTablesLabel, 56) :=
    by decide +kernel

omit [Kraken.Labels] in
private theorem pool_statics : ∀ o ∈ poolObjs, o ∈ setupObjs ∧ o ≠ .static (gPowTablesLabel, 56) := by decide +kernel

omit [Kraken.Labels] in
private theorem cold_sub : coldObjs ⊆ setupObjs := by decide +kernel

omit [Kraken.Labels] in
theorem setup_all : setupImage.Sub proveImageAll := setup_sub_prove.trans prove_sub_all

/-- The first entry's process. -/
theorem firstC (hF : HostFacts G C) : ColdAt proveImageAll (wrt 64) σ0 tbP (C scratchDtpoffLabel) scratchEmpty
    (mP G C) := by
  have hr := rtPre hF
  refine ColdAt.of_loaded (loaded hF) proveImageAll_statics (process_start hF) ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.1⟩ fun p
      hp ↦ ?_
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  show ((dP G C).get? p).isNone = true
  rw [dP_get, ite_eq_right (by omega)]
  rfl

/-- **The scratch of the one worker.** -/
theorem tlsC (hF : HostFacts G C) : TlsScratch σC 1 (fun _ ↦ tbP) (C scratchDtpoffLabel) (fun _ ↦ scratchEmpty)
    (dC G C) := by
  have h0 := firstC hF
  obtain ⟨e, h1⟩ := scratch_addr hF
  refine scratch_after h0.scratch h0.run.2.1 (fun q hq ↦ ?_) (fun q hm _ ↦ ?_) (fun _ hb ↦ nomatch hb) rfl
      (fun q _ hn ho ↦ hn ?_) fun b hb _ q hq ↦ .inl ?_
  · have hq : InRange (scratchCell tbP (C scratchDtpoffLabel)) 40 q := hq
    rw [e] at hq
    have := rgN hq (by omega)
    exact dC_high hF (by omega)
  · refine dX_some (Classical.byContradiction fun hx ↦ ?_)
    rw [show (mP G C).dmem = dP G C from rfl, dP_get, ite_eq_right hx] at hm
    cases hm
  · have := own_iff.1 ho
    exact WarmProve.heap_own (by omega)
  · have := live_at hb hq
    exact WarmProve.heap_own (by omega)

theorem coldC (hF : HostFacts G C) : ColdAt proveImage (wrt B) σC tbP (C scratchDtpoffLabel) scratchEmpty (mC G C) := by
  have h := firstC hF
  have hfix : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → (mC G C).dmem.get? q = (mP G C).dmem.get? q :=
      fun _ hr _ hq ↦ dC_fixed hF hr hq
  obtain ⟨v1, v2, v3, v4, v5⟩ := cold_values (tb := tbP) (d := dP G C) (d' := dC G C) fun o ho q hq ↦ by
    have hin := setupObj_in setup_all (cold_sub ho)
    obtain ⟨n1, n2⟩ := cold_statics o ho
    cases o with
    | static l => exact dC_static hF hin (fun e ↦ n1 (e ▸ rfl)) (fun e ↦ n2 (e ▸ rfl)) hq
    | cell l =>
      have := localC hF hin hq
      exact dC_high hF (by omega)
  exact {
    run := rtC hF
    once := v3 h.once
    std := v1 h.std
    worker := v5 h.worker
    threads := h.threads
    scratch := tlsC hF
    panic := v4 h.panic
    random := v2 h.random
    file := (fileC hF).of_sub prove_sub_all
    loader := (h.loader.of_same hfix).of_sub prove_sub_all
    image := fun r hr ↦ by
      have key : ∀ q, InRange r.1 r.2 q → q.toNat < 0x5000000 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) :=
          fun q hq ↦
        imageC hF (sub_regions ⟨r, hr, hq⟩)
      refine ⟨fun i hi ↦ dX_some (by have := key _ (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦
          ⟨fun ho ↦ ?_, fun b hb hx ↦ ?_⟩⟩
      · have := key q hq
        have := own_iff.1 ho
        omega
      · have := key q hq
        have := live_at hb hx
        omega
    hole := fun p hp ↦ by
      have hp : 2 ^ 62 ≤ p.toNat := hp.1
      show ((dC G C).get? p).isNone = true
      rw [dC, dX_get, ite_eq_right (by omega)]
      rfl }

/-! ## The two premises -/

theorem cold_fill (hF : HostFacts G C) (hS : S ≤ 0x1000000) : ColdFill (callC G C B S) 2 where
  cold := rfl
  lt := by decide
  tb := rfl
  link := (linkC hF).of_sub prove_sub_all
  start := coldC hF
  stack q hq hx := by
    have := stackC hS hq
    have := imageC hF (sub_regions hx)
    omega
  writes q hq hx := by
    have h1 := imageC hF (sub_regions hx)
    obtain ⟨r, hr, hin⟩ := hq
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hi := List.mem_range.1 hi
      have := rgN (n := 512) hin (by omega)
      omega
    · obtain rfl := List.mem_singleton.1 hr
      have := rgN (A := 0x20000060) (n := 8) hin (by decide)
      omega
  reads q hq o ho hx := by
    obtain ⟨h1, h2⟩ := pool_statics o ho
    have hin := setupObj_in setup_all h1
    have hr := imageC hF ⟨_, Obj.region hin, hx⟩
    rcases srcC hF hq with h | ⟨r, hr, h⟩ | h | h | h
    · unfold readC at h
      omega
    · exact obj_fixed (linkC hF) hin hr h hx
    · exact obj_disjoint (linkC hF) hin (b := .static (gPowTablesLabel, 56)) two_statics.2.1 h2 hx h
    · omega
    · omega

omit [Kraken.Labels] in
theorem dispatch_statics : ((poolLabel, 16) : Label × Nat) ∈ proveImageAll.statics ∧
    ((globalPanicCountLabel, 8) : Label × Nat) ∈ proveImageAll.statics := by
  decide +kernel

theorem static_nw (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) : NoWrap (addrOf s.1) s.2 :=
  (link_ok hF).noWrap _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hs, rfl⟩))

theorem static_low (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) {q : BitVec 64}
    (hq : InRange (addrOf s.1) s.2 q) :
    0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := by
  have := WarmProve.static_rg hF hs hq
  have := WarmProve.static_at hF hs
  omega

/-- What a dispatch of one worker reads, by address. -/
theorem dispC (hF : HostFacts G C) {q : BitVec 64} (h : DispatchReads 0 0 1 (tbP + addrOf workerIdDtpoffLabel) (dC G C)
    q ∨
    WorkerMem σC 0 1 (fun _ ↦ tbP) (dC G C) q) :
    (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ InRange (tbP + addrOf workerIdDtpoffLabel) 8 q := by
  have h1 : ¬ 2 ≤ 1 := by decide
  rcases h with (⟨h2, -⟩ | h | h | h | h) | ⟨i, -, ⟨h2, -⟩ | h⟩ | ⟨h2, -⟩
  · exact absurd h2 h1
  · exact .inl (static_low hF two_statics.1 (Nat.lt_of_lt_of_le h (by decide)))
  · exact .inl (static_low hF dispatch_statics.1 (Nat.lt_of_lt_of_le h (by decide)))
  · exact .inr h
  · exact .inl (static_low hF dispatch_statics.2 h)
  · exact absurd h2 h1
  · exact .inr h
  · exact absurd h2 h1

theorem regsC {q : BitVec 64} (h : InRegions ((callC G C B S).sc.regions 1) q) :
    InScratch (scratchCell tbP (C scratchDtpoffLabel)) scratchEmpty q := by
  obtain ⟨r, hr, hq⟩ := h
  obtain ⟨i, -, hr⟩ := List.mem_flatMap.1 hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl hq
  · exact .inr hq

/-- `IN_TASK`'s address, and its value. -/
theorem taskC (hF : HostFacts G C) : tbP + addrOf inTaskDtpoffLabel = BitVec.ofNat 64 (0x30000000 + C inTaskDtpoffLabel)
    ∧
    C inTaskDtpoffLabel + 1 ≤ 160 ∧ ProverAsm.Runtime.WordAt (dC G C) (tbP + addrOf inTaskDtpoffLabel) 1 0 := by
  have hit : C inTaskDtpoffLabel + 1 ≤ 160 := (hF.cell _ proveImageAll_statics.inTask).2
  have eit : tbP + addrOf inTaskDtpoffLabel = BitVec.ofNat 64 (0x30000000 + C inTaskDtpoffLabel) :=
      cell_addr hF proveImageAll_statics.inTask
  refine ⟨eit, hit, (first_state hF).inTask.of_agree fun i hi ↦ ?_⟩
  rw [eit]
  exact dC_high hF (by rw [nat_add (by omega)]; omega)

theorem readyC (hF : HostFacts G C) : PoolAtStart (some 2) σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel)
    (callC G C B S).sc (dC G C) := by
  have hc := coldC (B := B) hF
  have h1 : C workerIdDtpoffLabel + 8 ≤ 160 := (hF.cell _ proveImageAll_statics.worker).2
  have e : tbP + addrOf workerIdDtpoffLabel = BitVec.ofNat 64 (0x30000000 + C workerIdDtpoffLabel) :=
      cell_addr hF proveImageAll_statics.worker
  have a1 : NoWrap (tbP + addrOf workerIdDtpoffLabel) 8 := by
    unfold NoWrap
    rw [e, nat_ofNat (by omega)]
    omega
  have a2 : Mapped (dC G C) (addrOf poolLabel) poolStaticBytes := fun i hi ↦ dX_some (by
    have := static_low hF dispatch_statics.1 (q := addrOf poolLabel + BitVec.ofNat 64 i)
      (Nat.lt_of_lt_of_le (ProverAsm.Runtime.inRange_add hi) (by decide))
    omega)
  have a3 : CellsGot 1 (fun _ ↦ tbP) (C scratchDtpoffLabel) := fun i _ ↦
      ⟨(linkC hF).cellsGot (scratchCell tbP (C scratchDtpoffLabel), scratchCellBytes) (by
      rw [scratchCell_obj (tb := tbP) hc.loader.scratch]
      exact List.mem_map.mpr ⟨_, proveImageAll_statics.scratch, rfl⟩), fun p hp ↦ by
    rcases hp with hp | ⟨h0, -⟩
    · exact got_one ((linkC hF).cellsGot _ (List.mem_map.mpr ⟨_, proveImageAll_statics.worker, rfl⟩)) hp
    · omega⟩
  have a4 : ProverAsm.Runtime.WordAt (dC G C) (tbP + addrOf workerIdDtpoffLabel) 8 0 := hc.worker
  have a5 : NoPanic (dC G C) := hc.panic
  exact ⟨rfl, topology_at hF, a4, tlsC hF, rfl, a1, a2, a5, a3⟩

theorem sharedC (hF : HostFacts G C) (hS : S ≤ 0x1000000) :
    SharedApart σC S 0 0 1 (tbP + addrOf workerIdDtpoffLabel) (callC G C B S).sc [] (mC G C) := by
  refine ⟨fun q hq ↦ absurd hq.1 (by decide), Nat.le_trans (Nat.add_le_add_left (by decide) _)
      (static_nw hF two_statics.1),
    Nat.le_trans (Nat.add_le_add_left (by decide) _) (static_nw hF dispatch_statics.1), fun q hq ↦ ?_, fun h ↦
        absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  have h2 : (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x30000000 + C workerIdDtpoffLabel ≤ q.toNat ∧
      q.toNat < 0x30000000 + C workerIdDtpoffLabel + 8) :=
    (dispC hF hq).imp_right fun h ↦ localC hF proveImageAll_statics.worker h
  have h3 : C workerIdDtpoffLabel + 8 ≤ 160 := (hF.cell _ proveImageAll_statics.worker).2
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, WarmProve.got_byte hF (by omega), fun hx ↦ ?_⟩
  · have := stackC hS hx
    omega
  · have := own_iff.1 hx
    omega
  · rw [List.append_nil] at hx
    have := scratchC hF (regsC hx)
    have := (locals_apart hF).1
    omega

theorem rodata_low (hF : HostFacts G C) {q : BitVec 64} (h : InRegions fillRodata q) : q.toNat < 0x5000000 ∨
    (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := by
  obtain ⟨r, hr, hx⟩ := h
  refine imageC hF ⟨r, fixed_region ?_, hx⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact table_fixed (rodata_tables ht)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (buildRo_fixed (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).1
    · exact read_fixed (buildVtables_mem initVt_mem.1)

/-- The buffers of `TABLES` are off what the program only reads and off `TABLES`. -/
theorem gbRodC (hF : HostFacts G C) : ∀ q, InRegions (gPowBlocks (callC G C B S).m0.dmem) q → ¬ InRegions fillRodata q ∧
    ¬ InRange (addrOf gPowTablesLabel) 56 q :=
  fun q ⟨b, hb, h⟩ ↦ by
    rw [show (callC G C B S).m0.dmem = dC G C from rfl, (tables_at hF).2.2] at hb
    have h1 := live_at hb h
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hr := rodata_low hF hx
      omega
    · have := static_low hF two_statics.2.1 hx
      omega

theorem readsGtC (hF : HostFacts G C) : ∀ q, readC q → ¬ InRange (addrOf gPowTablesLabel) 56 q ∧
    ¬ InRegions (gPowBlocks (callC G C B S).m0.dmem) q := fun q hq ↦ by
  unfold readC at hq
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, h⟩ ↦ ?_⟩
  · have := static_low hF two_statics.2.1 h
    omega
  · rw [show (callC G C B S).m0.dmem = dC G C from rfl, (tables_at hF).2.2] at hb
    have := live_at hb h
    omega

theorem wsUseC (hF : HostFacts G C) (hS : S ≤ 0x1000000) : ∀ q, InRegions (callC G C B S).ws q → (callC G C B S).Usable
    q ∧
    ¬ PoolBytes σC 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (fun _ ↦ tbP) (dC G C) q ∧ (2 ≤ 1 → ¬ ThreadRo q) :=
        fun q hq ↦ by
  obtain ⟨-, hit, -⟩ := taskC hF
  have h := wsC hF hq
  have hq6 : 648 ≤ q.toNat := by omega
  have ha := locals_apart hF
  have nr : ¬ InRange (tbP + addrOf workerIdDtpoffLabel) 8 q := fun hx ↦ by
    have := localC hF proveImageAll_statics.worker hx
    dsimp only at this
    omega
  refine ⟨⟨dX_some (by omega), ?_, ⟨fun ho ↦ ?_, WarmProve.got_byte hF hq6, fun i _ hx ↦ ?_⟩, fun hx ↦ ?_⟩, fun hx ↦
      ?_, fun h ↦ absurd h (by decide)⟩
  · have h1 : ¬ 2 ≤ 1 := by decide
    rintro (⟨h2, -⟩ | hx | ⟨i, -, ⟨h2, -⟩ | hx⟩ | ⟨h2, -⟩)
    · exact h1 h2
    · exact nr hx
    · exact h1 h2
    · exact nr hx
    · exact h1 h2
  · have := own_iff.1 ho
    omega
  · have := scratchC hF hx
    omega
  · have := stackC hS hx
    omega
  · rcases dispC hF hx with hx | hx
    · omega
    · exact nr hx

theorem wsNwC (hF : HostFacts G C) : ∀ r ∈ (callC G C B S).ws, 0 < r.2 → NoWrap r.1 r.2 := fun r hr _ ↦ by
  obtain ⟨eit, hit, -⟩ := taskC hF
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_range.1 hi
    show (BitVec.ofNat 64 _).toNat + 512 ≤ _
    rw [nat_ofNat (by omega)]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact show (0x20000060#64).toNat + 8 ≤ 2 ^ 64 by decide
    · show (tbP + addrOf inTaskDtpoffLabel).toNat + 1 ≤ _
      rw [eit, nat_ofNat (by omega)]
      omega

theorem wsPwC (hF : HostFacts G C) : ((callC G C B S).ws.filter (0 < ·.2)).Pairwise fun r r' ↦
    Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨eit, hit, -⟩ := taskC hF
  refine List.Pairwise.filter _ (List.pairwise_append.2 ⟨?_, ?_, fun r hr r' hr' ↦ ?_⟩)
  · show argsC.regions.Pairwise _
    unfold Apart
    decide +kernel
  · refine .cons (fun r hr ↦ ?_) (.cons (fun _ h ↦ nomatch h) .nil)
    obtain rfl := List.mem_singleton.1 hr
    show (BitVec.ofNat 64 0x20000060).toNat + 8 ≤ (tbP + addrOf inTaskDtpoffLabel).toNat ∨ _
    rw [eit, nat_ofNat (by omega), nat_ofNat (by omega)]
    omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_range.1 hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · show (BitVec.ofNat 64 _).toNat + 512 ≤ (BitVec.ofNat 64 0x20000060).toNat ∨ (BitVec.ofNat 64 0x20000060).toNat + 8
        ≤ (BitVec.ofNat 64 _).toNat
      rw [nat_ofNat (by omega), nat_ofNat (by omega)]
      omega
    · show (BitVec.ofNat 64 _).toNat + 512 ≤ (tbP + addrOf inTaskDtpoffLabel).toNat ∨ _
      rw [eit, nat_ofNat (by omega), nat_ofNat (by omega)]
      omega

theorem entry (hF : HostFacts G C) (hS : S ≤ 0x1000000) : Entry (callC G C B S) := by
  have hl := link_ok hF
  have hf := fileC hF
  obtain ⟨t1, t2, -⟩ := tables_at hF
  exact {
    df := rfl
    align := show (0x40000008#64).toNat % 16 = 8 by decide
    rtPre := rtPreC hF hS
    ready := readyC (B := B) (S := S) hF
    shared := sharedC (B := B) hF hS
    scr := fun q hq hs ↦ by
      have := scratchC hF (regsC hq)
      have := stackC hS hs
      have := (scratch_addr hF).2
      omega
    panicNw := static_nw hF dispatch_statics.2
    tlsNw := hl.noWrap _ (List.mem_append_left _ (tls_fixed inTask_tls))
    tlsWord := ((loaded hF).loader.of_same (m' := mC G C) fun _ hr _ hq ↦ dC_fixed hF hr hq).tls _ inTask_tls
    inTask := (taskC hF).2.2
    self := trivial
    rcx := rfl
    winLen := rfl
    winsH := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact .inr rfl
    rowsLe := Nat.zero_le _
    keccakIn := fun h ↦ nomatch h
    ctxAt := ctxC fun _ _ ↦ rfl
    winAt := winsC
    ctxNw := show (0x20000000#64).toNat + 96 ≤ 2 ^ 64 by decide
    wslNw := show (0x20000100#64).toNat + 16 * 8 ≤ 2 ^ 64 by decide
    det := fun d hd ↦ ctxC hd
    ctxReads := fun i hi ↦ .inl (by
      have := nat_add (A := 0x20000000) (i := i) (by omega)
      show 0x20000000 ≤ (BitVec.ofNat 64 0x20000000 + BitVec.ofNat 64 i).toNat ∧
          (BitVec.ofNat 64 0x20000000 + BitVec.ofNat 64 i).toNat < _
      omega)
    wslReads := fun i hi ↦ .inr (by
      have hi : i < 128 := hi
      have := nat_add (A := 0x20000100) (i := i) (by omega)
      show 0x20000100 ≤ (BitVec.ofNat 64 0x20000100 + BitVec.ofNat 64 i).toNat ∧
          (BitVec.ofNat 64 0x20000100 + BitVec.ofNat 64 i).toNat < _
      omega)
    selfReads := fun _ h ↦ nomatch h
    rowsReads := fun ta hta i hi ↦ .inr (by
      have h3 : UsizeAt (dC G C) (off (BitVec.ofNat 64 0x20000000) 24) (BitVec.ofNat 64 0x20000180).toNat :=
        usz_ws ctx_holds 3 _ (by decide) (by decide) (by decide) (by decide)
      obtain rfl := BitVec.eq_of_toNat_eq (ProverAsm.Commit.X64.Absorb.usizeAt_unique hta h3)
      have := nat_add (A := 0x20000180) (i := 88 + i) (by omega)
      show 0x20000100 ≤ (BitVec.ofNat 64 0x20000180 + BitVec.ofNat 64 (88 + i)).toNat ∧
          (BitVec.ofNat 64 0x20000180 + BitVec.ofNat 64 (88 + i)).toNat < _
      omega)
    padReads := fun pp hpp i hi ↦ .inr (by
      have hi : i < 64 := hi
      have h1 : UsizeAt (dC G C) (off (BitVec.ofNat 64 0x20000000) 8) (BitVec.ofNat 64 0x20000280).toNat :=
        usz_ws ctx_holds 1 _ (by decide) (by decide) (by decide) (by decide)
      obtain rfl := BitVec.eq_of_toNat_eq (ProverAsm.Commit.X64.Absorb.usizeAt_unique hpp h1)
      have := nat_add (A := 0x20000280) (i := i) (by omega)
      show 0x20000100 ≤ (BitVec.ofNat 64 0x20000280 + BitVec.ofNat 64 i).toNat ∧
          (BitVec.ofNat 64 0x20000280 + BitVec.ofNat 64 i).toNat < _
      omega)
    vts := (job_slots hl hf).2.1
    tables := fun t ht ↦ hf.table t (rodata_tables ht)
    rc := (hf.table _ (keccakFTables_sub (List.mem_singleton_self _))).1
    gInitVt := (job_slots hl hf).2.2
    rodNw := fillRodata_placed hl
    gTables := t1
    built := t2
    readsGt := readsGtC hF
    gbRod := gbRodC hF
    src := fun q hq ↦ src_ok hF hS hq
    wsUse := wsUseC hF hS
    wsNw := wsNwC hF
    wsPw := wsPwC hF }

/-- **The premises of a fill in a process with no pool hold together**: `SET`'s fill, two tasks, two threads detected.
-/
theorem cold_fill_entry (hF : HostFacts G C) (hS : S ≤ 0x1000000) : Entry (callC G C B S) ∧ ColdFill (callC G C B S) 2 ∧
    2 ≤ (callC G C B S).a.height / 32 := ⟨entry hF hS, cold_fill hF hS, show 2 ≤ 64 / 32 by decide⟩

omit [Kraken.Labels] in
/-- The stack that `cold_fills_spec` asks for, with `0x10000` bytes for each callee, is one of these. -/
theorem cold_stack : ∃ S ≤ 0x1000000, 0x10000 + 72464 ≤ S ∧ 72464 + 0x10000 + drainFrame ≤ S ∧ 72464 + 0x10000 + 8 ≤
    S := ⟨0x100000, by decide⟩

end

end

#guard_axioms cold_fill_entry

end ProverAsm.Witness.ColdFill
