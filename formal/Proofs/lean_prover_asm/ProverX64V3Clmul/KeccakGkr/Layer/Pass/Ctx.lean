module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Dispatch
public import ProverX64V3Clmul.KeccakGkr.Value.Ctx
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval
import ProverAsm.Heavy

/-!
# `Round::pass`'s claim closures: a claim, its bytes and its frame (x86-64)

What the two closures (`FoldPass`, `TablePass`) share, for any copy of the code. The bytes that a claim uses are of six kinds (`Kd`), no two of which have a byte in common
(`Cx.Ok.one`): those that it only reads, its frame's locals, the saved registers with the return address, its worker's slot, the slot's buffer, and its tasks' rows in the
table. A walk names its regions with their kinds, and that is enough: `Mem.win` gives its windows, `Mem.walk` what it leaves.

- `Cx`, `Cx.Ok`: one claim, and what its entry gives. `B` is the frame's base, where a call puts its return address; the locals are the `F` bytes from there.
- `Buf`: a buffer in the claim's hands, from an earlier claim of the worker or from its own `calloc`.
- `Mem`: the memory that the body keeps, with the words `l` of the locals. `Mem.step`, `Mem.walk`, `Mem.back`: after a change, a walk, a call of the allocator.
- `SlotAt`, `RowsUpTo`: the slot with its sums, and the rows of the tasks done.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off apart_of_off lim_at ldW ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)

@[expose] public section

/-- The kinds of a claim's bytes (see the module's docstring). -/
inductive Kd
  | fix
  | loc
  | sav
  | slot
  | buf
  | tab
  deriving DecidableEq

/-- **One claim** `c` of the job, entered at `m0` with `S` bytes of stack, `S'` of them for the runtime's functions; `tb` its thread's block, `e` the memory at the dispatch's start,
`B` and `F` the frame's base and its locals' size. -/
structure Cx where
  E : PassEnv
  L : PassLay
  M : PassModel
  R : RoundPtrs
  WRd : BitVec 64 → Prop
  rt : Runtime
  S : Nat
  S' : Nat
  m0 : MachineData
  tb : BitVec 64
  c : Claim
  e : DataMem
  B : BitVec 64
  F : Nat
  stp : MachineState → Prop

namespace Cx
variable (x : Cx)

/-- The worker's slot. -/
def sl : BitVec 64 := slotAddr x.L x.c.worker

/-- The saved registers, and after them the return address. -/
def V : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 48

/-- The saved words: the callee-saved registers as the prologue pushes them, and the return address. -/
def savW (i : Nat) : BitVec 64 :=
  [reg x.m0 .rbx, reg x.m0 .r12, reg x.m0 .r13, reg x.m0 .r14, reg x.m0 .r15, reg x.m0 .rbp, word x.m0.dmem (rspOf x.m0)].getD i 0

section
variable [Kraken.Labels]

/-- What the claim reads besides its own bytes, and what it writes besides its stack. -/
def RN : BitVec 64 → Prop := RdNum True x.tb (PassRd x.E x.R x.WRd)
def WN : BitVec 64 → Prop := (passSlot x.L x.M).slots.Wr ((passSlot x.L x.M).Wr (RowsOut x.L x.M)) x.m0 x.c

abbrev rd (bs : List (BitVec 64 × Nat)) : BitVec 64 → Prop := AllocRd x.S x.RN x.WN x.m0 bs
abbrev wr (bs : List (BitVec 64 × Nat)) : BitVec 64 → Prop := AllocWr x.S x.WN x.m0 bs

/-- The claim's own steps. -/
abbrev tr [Host] (bs : List (BitVec 64 × Nat)) : MachineState → (MachineState → Prop) → Prop := RunStepIn Host.exe x.rt.loose (x.rd bs) (x.wr bs)

/-- **The bytes of each kind**, `p` the buffer. -/
def In (p : Option (BitVec 64)) : Kd → BitVec 64 → Prop
  | .fix, q => x.RN q ∨ HeapGot q
  | .loc, q => InRange x.B x.F q
  | .sav, q => InRange x.V 56 q
  | .slot, q => (passSlot x.L x.M).Line x.c.worker q
  | .buf, q => ∃ a, p = some a ∧ InRange a (bufBytes x.M) q
  | .tab, q => RowsOut x.L x.M x.c q

end

end Cx

/-- **What the claim's entry gives.** -/
structure Cx.Ok [Kraken.Labels] (x : Cx) (WInv : DataMem → Prop) : Prop where
  lt : x.c.start < x.c.stop
  le : x.c.stop ≤ x.M.nTasks
  w : x.c.worker < x.M.T
  rdi : reg x.m0 .rdi = x.E.env
  rsi : (reg x.m0 .rsi).toNat = x.c.start
  rdx : (reg x.m0 .rdx).toNat = x.c.stop
  stack : StackOk x.m0 x.S
  align : (rspOf x.m0).toNat % 16 = 8
  df : x.m0.df = false
  budget : x.rt.budget ≤ x.S'
  /-- The frame: the locals below the saved registers, the callees' stack below them. -/
  bAl : x.B.toNat % 16 = 8
  bHi : x.B.toNat + x.F + 48 ≤ (rspOf x.m0).toNat
  bLo : (rspOf x.m0).toNat - x.S + (addFrame + x.S') ≤ x.B.toNat
  f8 : 8 ≤ x.F
  inp : PassIn x.E x.L x.M x.R WInv x.WRd x.e
  rows : x.L.rowsOff = 0 ∨ x.L.rowsOff = 24
  same : ∀ q, (PassRd x.E x.R x.WRd q ∨ RowsOut x.L x.M x.c q) → x.m0.dmem.get? q = x.e.get? q
  off : ∀ q, scratchRet x.m0 x.S q → ¬ PassJ x.E x.L x.M x.R x.WRd q
  map : ∀ q, PassJ x.E x.L x.M x.R x.WRd q → (x.m0.dmem.get? q).isSome
  num : NumSeen x.S (PassJ x.E x.L x.M x.R x.WRd) x.tb x.c.worker x.m0
  got : GotSeen x.m0 x.S

/-- **A buffer in the claim's hands**, which holds the blocks `bs`. -/
structure Buf [Kraken.Labels] (x : Cx) (bs : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop where
  noWrap : NoWrap a (bufBytes x.M)
  wr : ∀ q, InRange a (bufBytes x.M) q → x.wr bs q
  off : ∀ q, InRange a (bufBytes x.M) q → ¬ (x.RN q ∨ HeapGot q) ∧ ¬ scratchRet x.m0 x.S q ∧ ¬ (passSlot x.L x.M).Line x.c.worker q ∧ ¬ RowsOut x.L x.M x.c q

/-- The buffer, if there is one yet. -/
def BufO [Kraken.Labels] (x : Cx) (bs : List (BitVec 64 × Nat)) (p : Option (BitVec 64)) : Prop := ∀ a, p = some a → Buf x bs a

/-- A region of one kind. -/
def Rg [Kraken.Labels] (x : Cx) (p : Option (BitVec 64)) (r : Kd × BitVec 64 × Nat) : Prop :=
  0 < r.2.2 ∧ NoWrap r.2.1 r.2.2 ∧ ∀ i < r.2.2, x.In p r.1 (r.2.1 + BitVec.ofNat 64 i)

/-- **The memory that the body keeps**, with the words `l` of the locals. -/
structure Mem [Kraken.Labels] (x : Cx) (p : Option (BitVec 64)) (l : List (Nat × BitVec 64)) (d : DataMem) : Prop where
  map : ∀ κ q, x.In p κ q → (d.get? q).isSome
  low : ∀ q, scratchRet x.m0 x.S q → (d.get? q).isSome
  fix : ∀ q, x.In p .fix q → d.get? q = x.m0.dmem.get? q
  sav : ∀ i < 7, WordAt d (x.V + BitVec.ofNat 64 (8 * i)) 8 (x.savW i).toNat
  words : ∀ w ∈ l, WordAt d (x.B + BitVec.ofNat 64 w.1) 8 w.2.toNat

/-- The regions' kinds: only the first is the locals, a written kind has one region, and `ro` has those that are only read. -/
def kOk (ks : List Kd) (ro : List Nat) : Bool :=
  (List.range ks.length).all fun i ↦ match ks.getD i .sav with
    | .fix => ro.contains i
    | .sav => false
    | κ => !ro.contains i && (List.range ks.length).all fun j ↦ i == j || ks.getD j .sav != κ

/-- The writes `lim` of a walk: in regions of a written kind, and off the words `l` of the locals. -/
def limOk (ks : List (Kd × Nat)) (lim : List (Nat × Nat × Nat)) (l : List (Nat × BitVec 64)) : Bool :=
  lim.all fun z ↦ match ks[z.1]? with
    | some (.loc, n) => z.1 == 0 && decide (z.2.2 ≤ n) && l.all fun w ↦ decide (z.2.2 ≤ w.1) || decide (w.1 + 8 ≤ z.2.1)
    | some (.fix, _) => false
    | some (.sav, _) => false
    | some (_, n) => decide (z.2.2 ≤ n)
    | none => true

/-- The kind `κ` has no write in `lim`. -/
def spares (ks : List (Kd × Nat)) (lim : List (Nat × Nat × Nat)) (κ : Kd) : Bool :=
  lim.all fun z ↦ match ks[z.1]? with
    | some (κ', _) => decide (κ' ≠ κ)
    | none => true

/-- **The worker's slot is full**: its buffer is at `a`, its sums are `v`. -/
structure SlotAt (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (d : DataMem) : Prop where
  full : wordOf d x.sl 8 ≠ emptyWord
  ptr : slotBuf d x.L x.c.worker = a
  holds : SlotHolds x.L x.M x.c.worker v d

/-- The rows of the claim's tasks below `t` are in the table. -/
def RowsUpTo (x : Cx) (t : Nat) (d : DataMem) : Prop := ∀ u, x.c.start ≤ u → u < t → RowsAt x.L x.M u d

end

public section

section
variable [Kraken.Labels] {x : Cx} {WInv : DataMem → Prop}

namespace Cx.Ok
variable (hx : x.Ok WInv)
include hx

theorem nums : x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 ∧ x.V.toNat = (rspOf x.m0).toNat - 48 ∧ x.B.toNat + x.F + 48 ≤ (rspOf x.m0).toNat ∧
    (rspOf x.m0).toNat - x.S + (4816 + x.S') ≤ x.B.toNat := by
  obtain ⟨h1, h2, -⟩ := hx.stack
  have h3 := hx.bHi
  have h4 := hx.bLo
  have hr := (rspOf x.m0).isLt
  refine ⟨h1, h2, ?_, h3, h4⟩
  unfold Cx.V
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem stk_iff {q : BitVec 64} : scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 := by
  obtain ⟨h1, h2, -, -, -⟩ := hx.nums
  have lo : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [lo]; omega), lo]
  omega

theorem loc_nw : NoWrap x.B x.F := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx.nums
  unfold NoWrap
  omega

theorem sav_nw : NoWrap x.V 56 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx.nums
  unfold NoWrap
  omega

theorem loc_stk {q : BitVec 64} (h : InRange x.B x.F q) : scratchRet x.m0 x.S q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx.nums
  have := (Sym.inRange_iff hx.loc_nw).1 h
  rw [hx.stk_iff]
  omega

theorem sav_stk {q : BitVec 64} (h : InRange x.V 56 q) : scratchRet x.m0 x.S q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx.nums
  have := (Sym.inRange_iff hx.sav_nw).1 h
  rw [hx.stk_iff]
  omega

theorem loc_sav {q : BitVec 64} (h : InRange x.B x.F q) : ¬ InRange x.V 56 q := fun h' ↦ by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx.nums
  have := (Sym.inRange_iff hx.sav_nw).1 h'
  have := (Sym.inRange_iff hx.loc_nw).1 h
  omega

/-- The stack is data memory at the entry. -/
theorem stk0 {q : BitVec 64} (hq : scratchRet x.m0 x.S q) : (x.m0.dmem.get? q).isSome := by
  have h := hx.stk_iff.1 hq
  obtain ⟨h1, h2, -⟩ := hx.nums
  have lo : (rspOf x.m0 - BitVec.ofNat 64 x.S).toNat = (rspOf x.m0).toNat - x.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (a := q) (n := x.S + 8) (by omega) (by omega)
  exact hx.stack.2.2 j hj

theorem task_lt {t : Nat} (h : t < x.c.stop) : t < x.M.nTasks := Nat.lt_of_lt_of_le h hx.le

theorem slot_in {q : BitVec 64} (h : (passSlot x.L x.M).Line x.c.worker q) : InRange x.L.slots (slotStride * x.M.T) q := hx.inp.line_slots hx.w h

theorem tab_in {q : BitVec 64} (h : RowsOut x.L x.M x.c q) : InRange x.L.dst (dstBytes x.M) q := by
  obtain ⟨t, -, h2, h3⟩ := h
  exact hx.inp.taskOut_dst (hx.task_lt h2) h3

theorem slot_off {q : BitVec 64} (h : (passSlot x.L x.M).Line x.c.worker q) : ¬ scratchRet x.m0 x.S q ∧ ¬ (x.RN q ∨ HeapGot q) ∧ ¬ RowsOut x.L x.M x.c q := by
  have h1 := hx.slot_in h
  have h2 := hx.inp.slotsApart q h1
  refine ⟨fun hs ↦ hx.off q hs (.inr (.inl h1)), ?_, fun ht ↦ h2.2 (hx.tab_in ht)⟩
  rintro ((h3 | h3) | h3)
  · exact h2.1 h3
  · exact hx.num.job q h3.2 (.inr (.inl h1))
  · exact hx.inp.gotApart q (.inl h1) h3

theorem tab_off {q : BitVec 64} (h : RowsOut x.L x.M x.c q) : ¬ scratchRet x.m0 x.S q ∧ ¬ (x.RN q ∨ HeapGot q) := by
  have h1 := hx.tab_in h
  refine ⟨fun hs ↦ hx.off q hs (.inr (.inr h1)), ?_⟩
  rintro ((h3 | h3) | h3)
  · exact hx.inp.dstApart q h1 h3
  · exact hx.num.job q h3.2 (.inr (.inr h1))
  · exact hx.inp.gotApart q (.inr h1) h3

theorem fix_off {q : BitVec 64} (h : x.RN q ∨ HeapGot q) : ¬ scratchRet x.m0 x.S q := fun hs ↦ by
  rcases h with (h | h) | ⟨l, hl, -, h⟩
  · exact hx.off q hs (.inl h)
  · exact hx.num.stack q h.2 hs
  · obtain ⟨h1, h2⟩ := (Sym.inRange_iff (hx.got.1 l hl).2).1 h
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    exact hx.got.2 _ hs l hl i hi (BitFold.start_in (by decide))

/-- **A byte has one kind.** -/
theorem one {bs : List (BitVec 64 × Nat)} {p : Option (BitVec 64)} (hb : BufO x bs p) {κ κ' : Kd} {q : BitVec 64} (h : x.In p κ q) (h' : x.In p κ' q) : κ = κ' := by
  have buf : x.In p .buf q → ¬ (x.RN q ∨ HeapGot q) ∧ ¬ scratchRet x.m0 x.S q ∧ ¬ (passSlot x.L x.M).Line x.c.worker q ∧ ¬ RowsOut x.L x.M x.c q :=
    fun ⟨a, ha, hq⟩ ↦ (hb a ha).off q hq
  have ord : ∀ {κ κ' : Kd}, κ.ctorIdx < κ'.ctorIdx → x.In p κ q → x.In p κ' q → False := fun {κ κ'} hlt h h' ↦ by
    cases κ <;> cases κ' <;> first
      | exact absurd hlt (by decide)
      | exact hx.fix_off h (hx.loc_stk h')
      | exact hx.fix_off h (hx.sav_stk h')
      | exact (hx.slot_off h').2.1 h
      | exact (buf h').1 h
      | exact (hx.tab_off h').2 h
      | exact hx.loc_sav h h'
      | exact (hx.slot_off h').1 (hx.loc_stk h)
      | exact (hx.slot_off h').1 (hx.sav_stk h)
      | exact (buf h').2.1 (hx.loc_stk h)
      | exact (buf h').2.1 (hx.sav_stk h)
      | exact (hx.tab_off h').1 (hx.loc_stk h)
      | exact (hx.tab_off h').1 (hx.sav_stk h)
      | exact (buf h').2.2.1 h
      | exact (hx.slot_off h).2.2 h'
      | exact (buf h).2.2.2 h'
  rcases Nat.lt_trichotomy κ.ctorIdx κ'.ctorIdx with h1 | h1 | h1
  · exact (ord h1 h h').elim
  · revert h1; cases κ <;> cases κ' <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))
  · exact (ord h1 h' h).elim

/-- A kind's bytes may be read, and written but for the first and the saved registers. -/
theorem rd_wr {bs : List (BitVec 64 × Nat)} {p : Option (BitVec 64)} (hb : BufO x bs p) {κ : Kd} {q : BitVec 64} (h : x.In p κ q) :
    x.rd bs q ∧ (κ ≠ .fix → x.wr bs q) := by
  have w : ∀ {q}, x.wr bs q → x.rd bs q := fun h ↦ by
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr h)))
  cases κ with
  | fix => exact ⟨h.elim .inl fun h ↦ .inr (.inr (.inr (.inl h))), fun h ↦ absurd rfl h⟩
  | loc => exact ⟨w (.inr (.inl (hx.loc_stk h))), fun _ ↦ .inr (.inl (hx.loc_stk h))⟩
  | sav => exact ⟨w (.inr (.inl (hx.sav_stk h))), fun _ ↦ .inr (.inl (hx.sav_stk h))⟩
  | slot => exact ⟨w (.inl (.inl (.inl h))), fun _ ↦ .inl (.inl (.inl h))⟩
  | buf => obtain ⟨a, ha, hq⟩ := h; exact ⟨w ((hb a ha).wr q hq), fun _ ↦ (hb a ha).wr q hq⟩
  | tab => exact ⟨w (.inl (.inl (.inr h))), fun _ ↦ .inl (.inl (.inr h))⟩

/-! ### The callees' stack -/

/-- A callee's stack, `n` bytes below the frame. -/
theorem low {m : MachineData} (h : rspOf m = x.B) {n : Nat} (hn : n ≤ 4816 + x.S') {q : BitVec 64} (hq : scratchRet m n q) :
    scratchRet x.m0 x.S q ∧ q.toNat < x.B.toNat + 8 ∧ (scratch m n q → q.toNat < x.B.toNat) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx.nums
  have h8 := hx.f8
  have lo : (rspOf m - BitVec.ofNat 64 n).toNat = x.B.toNat - n := by rw [h, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratchRet at hq
  rw [Sym.inRange_iff (by omega), lo] at hq
  refine ⟨by rw [hx.stk_iff]; omega, by omega, fun hs ↦ ?_⟩
  unfold scratch at hs
  rw [Sym.inRange_iff (by omega), lo] at hs
  omega

theorem stackOk {m : MachineData} (h : rspOf m = x.B) {n : Nat} (hn : n ≤ 4816 + x.S') (hm : ∀ q, scratchRet x.m0 x.S q → (m.dmem.get? q).isSome) : StackOk m n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx.nums
  have h8 := hx.f8
  exact ⟨by rw [h]; omega, by rw [h]; omega, fun i hi ↦ hm _ (hx.low h hn (LibcWitness.inRange_ofNat hi (by omega))).1⟩

/-- The calling rule at a call from the frame's base. -/
theorem rule {m : MachineData} (h : rspOf m = x.B) (hd : m.df = false) : CallRule m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx.nums
  have h8 := hx.f8
  have h9 := hx.bAl
  exact .of (by rw [h]; omega) hd

theorem heapCall {st : MachineState} (h : rspOf st.data = x.B) (hdf : st.data.df = false)
    (hm : ∀ q, scratchRet x.m0 x.S q → (st.data.dmem.get? q).isSome) : HeapCall x.rt x.S x.S' x.m0 st :=
  ⟨hx.budget, hx.stackOk h (by omega) hm, fun q hq ↦ (hx.low h (by omega) hq).1, hx.rule h hdf⟩

/-- A byte of a kind is not in a callee's stack. -/
theorem kd_low {bs : List (BitVec 64 × Nat)} {p : Option (BitVec 64)} (hb : BufO x bs p) {m : MachineData} (h : rspOf m = x.B) {n : Nat} (hn : n ≤ 4816 + x.S')
    {κ : Kd} {q : BitVec 64} (hq : x.In p κ q) : ¬ scratch m n q := fun hs ↦ by
  obtain ⟨l1, -, l2⟩ := hx.low h hn (LibcWitness.scratch_scratchRet hs)
  have l2 := l2 hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx.nums
  cases κ with
  | fix => exact hx.fix_off hq l1
  | loc => have := (Sym.inRange_iff hx.loc_nw).1 hq; omega
  | sav => have := (Sym.inRange_iff hx.sav_nw).1 hq; omega
  | slot => exact (hx.slot_off hq).1 l1
  | buf => obtain ⟨a, ha, hq⟩ := hq; exact ((hb a ha).off q hq).2.1 l1
  | tab => exact (hx.tab_off hq).1 l1

end Cx.Ok

/-! ## The regions -/

theorem Cx.Ok.locR (hx : x.Ok WInv) {p : Option (BitVec 64)} : Rg x p (.loc, x.B, x.F) :=
  ⟨by have := hx.f8; show 0 < x.F; omega, hx.loc_nw, fun i hi ↦ LibcWitness.inRange_ofNat hi (by have := hx.loc_nw; unfold NoWrap at this; show x.F ≤ _; omega)⟩

/-- A region that the job reads, all of it in one of `PassRd`'s. -/
theorem rdR {p : Option (BitVec 64)} {a : BitVec 64} {n : Nat} (hn : 0 < n) (hw : NoWrap a n) (h : ∀ i < n, PassRd x.E x.R x.WRd (a + BitVec.ofNat 64 i)) :
    Rg x p (.fix, a, n) := ⟨hn, hw, fun i hi ↦ .inl (.inl (h i hi))⟩

theorem Cx.Ok.numR (hx : x.Ok WInv) {p : Option (BitVec 64)} : Rg x p (.fix, x.tb + addrOf workerIdDtpoffLabel, 8) :=
  ⟨Nat.succ_pos _, hx.num.noWrap, fun i hi ↦ .inl (.inr ⟨trivial, LibcWitness.inRange_ofNat hi (by decide)⟩)⟩

theorem Cx.Ok.gotR (hx : x.Ok WInv) {p : Option (BitVec 64)} {g : Label} (hl : g ∈ runtimeSyms) (hne : g ≠ "__tls_get_addr") : Rg x p (.fix, gotAddr g, 8) :=
  ⟨Nat.succ_pos _, (hx.got.1 g hl).2, fun i hi ↦ .inr ⟨g, hl, hne, LibcWitness.inRange_ofNat hi (by decide)⟩⟩

theorem Cx.Ok.slotR (hx : x.Ok WInv) {p : Option (BitVec 64)} : Rg x p (.slot, x.sl, 640) := by
  have h1 : x.L.slots.toNat + 640 * x.M.T ≤ 2 ^ 64 := hx.inp.slotsNw
  have h2 := hx.w
  have e : x.sl.toNat = x.L.slots.toNat + 640 * x.c.worker := Sym.toNat_add_ofNat _ _ (show x.L.slots.toNat + 640 * x.c.worker < 2 ^ 64 by omega)
  exact ⟨Nat.succ_pos _, by unfold NoWrap; show x.sl.toNat + 640 ≤ _; omega, fun i hi ↦ LibcWitness.inRange_ofNat hi (show 640 ≤ 2 ^ 64 by decide)⟩

theorem bufBytes_pos (hx : x.Ok WInv) : 0 < bufBytes x.M ∧ bufBytes x.M ≤ 153600 := by
  have := hx.inp.group
  unfold bufBytes rowBytes
  omega

theorem Buf.bufR (hx : x.Ok WInv) {bs : List (BitVec 64 × Nat)} {a : BitVec 64} (hb : Buf x bs a) : Rg x (some a) (.buf, a, bufBytes x.M) :=
  ⟨(bufBytes_pos hx).1, hb.noWrap, fun i hi ↦ ⟨a, rfl, LibcWitness.inRange_ofNat hi (by have := (bufBytes_pos hx).2; show bufBytes x.M ≤ _; omega)⟩⟩

/-- A part of a region. -/
theorem Rg.sub {p : Option (BitVec 64)} {κ : Kd} {a : BitVec 64} {n o m : Nat} (h : Rg x p (κ, a, n)) (hm : 0 < m) (ho : o + m ≤ n) : Rg x p (κ, a + BitVec.ofNat 64 o, m) := by
  obtain ⟨-, h2, h3⟩ := h
  have h2 : a.toNat + n ≤ 2 ^ 64 := h2
  refine ⟨hm, ?_, fun i hi ↦ by show x.In p κ (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i); rw [add_off]; exact h3 _ (by show o + i < n; have : i < m := hi; omega)⟩
  show (a + BitVec.ofNat 64 o).toNat + m ≤ 2 ^ 64
  rw [Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- The bytes of a region. -/
theorem Rg.in {p : Option (BitVec 64)} {r : Kd × BitVec 64 × Nat} (h : Rg x p r) {q : BitVec 64} (hq : InRange r.2.1 r.2.2 q) : x.In p r.1 q := by
  obtain ⟨h1, h2⟩ := (Sym.inRange_iff h.2.1).1 hq
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact h.2.2 i hi

/-- Regions of two kinds are apart. -/
theorem Cx.Ok.apart (hx : x.Ok WInv) {bs : List (BitVec 64 × Nat)} {p : Option (BitVec 64)} (hb : BufO x bs p) {r r' : Kd × BitVec 64 × Nat} (h : Rg x p r) (h' : Rg x p r')
    (hne : r.1 ≠ r'.1) : Apart r.2.1 r.2.2 r'.2.1 r'.2.2 :=
  apart_of_off h.1 h'.1 (fun i hi hq ↦ hne (hx.one hb (h.2.2 i hi) (h'.in hq))) h'.2.1

/-! ## The memory that stays -/

section
variable {bs : List (BitVec 64 × Nat)} {p : Option (BitVec 64)} {l l' : List (Nat × BitVec 64)} {d d' : DataMem}

/-- **`Mem` across a change** that leaves what the claim only reads, the saved registers and the words `l'`. -/
theorem Mem.step (h : Mem x p l d) (hk : Kept d d') (hf : ∀ κ, κ = .fix ∨ κ = .sav → ∀ q, x.In p κ q → d'.get? q = d.get? q)
    (hsub : ∀ w ∈ l', w ∈ l) (hl : ∀ w ∈ l', ∀ i < 8, d'.get? (x.B + BitVec.ofNat 64 (w.1 + i)) = d.get? (x.B + BitVec.ofNat 64 (w.1 + i))) : Mem x p l' d' where
  map κ q hq := hk q (h.map κ q hq)
  low q hq := hk q (h.low q hq)
  fix q hq := (hf _ (.inl rfl) q hq).trans (h.fix q hq)
  sav i hi := (h.sav i hi).of_agree fun j hj ↦ by
    rw [add_off]; exact hf _ (.inr rfl) _ (LibcWitness.inRange_ofNat (by omega) (by decide))
  words w hw := (h.words w (hsub w hw)).of_agree fun i hi ↦ by rw [add_off]; exact hl w hw i hi

/-- One more word of the locals. -/
theorem Mem.cons (h : Mem x p l d) {o : Nat} {v : BitVec 64} (hw : WordAt d (x.B + BitVec.ofNat 64 o) 8 v.toNat) : Mem x p ((o, v) :: l) d :=
  ⟨h.map, h.low, h.fix, h.sav, fun w hw' ↦ by
    rcases List.mem_cons.1 hw' with rfl | hw'
    · exact hw
    · exact h.words w hw'⟩

theorem Mem.sub (h : Mem x p l d) (hl : ∀ w ∈ l', w ∈ l) : Mem x p l' d := { h with words := fun w hw ↦ h.words w (hl w hw) }

/-- **The windows of a walk** whose regions are of the given kinds. -/
theorem Mem.win (hx : x.Ok WInv) (hb : BufO x bs p) (h : Mem x p l d) {rs : List (Kd × BitVec 64 × Nat)} {ro : List Nat} (hr : AllOf (Rg x p) rs)
    (hk : kOk (rs.map (·.1)) ro = true) : Win (x.rd bs) (x.wr bs) d (rs.map (·.2)) ro := by
  have hr : ∀ r ∈ rs, Rg x p r := fun r h ↦ mem_of_allOf hr h
  refine ⟨fun r h' ↦ ?_, fun i r hi ↦ ?_⟩
  · obtain ⟨r1, h1, rfl⟩ := List.mem_map.1 h'
    obtain ⟨-, h2, h3⟩ := hr r1 h1
    exact ⟨fun i hi ↦ h.map _ _ (h3 i hi), h2, fun i hi ↦ (hx.rd_wr hb (h3 i hi)).1⟩
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨r, hi, rfl⟩ := hi
    have hlt := (List.getElem?_eq_some_iff.1 hi).1
    have e : ∀ {j : Nat} {r : Kd × BitVec 64 × Nat}, rs[j]? = some r → (rs.map (·.1)).getD j .sav = r.1 := fun {j r} hj ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hj]; rfl
    have hk := List.all_eq_true.1 hk i (List.mem_range.2 (by rw [List.length_map]; exact hlt))
    rw [e hi] at hk
    have other : r.1 ≠ .fix → (∀ j < (rs.map (·.1)).length, i = j ∨ (rs.map (·.1)).getD j .sav ≠ r.1) → ((∀ j < r.2.2, x.wr bs (r.2.1 + BitVec.ofNat 64 j)) ∧
        ∀ j r', j ≠ i → (rs.map (·.2))[j]? = some r' → Apart r.2.1 r.2.2 r'.1 r'.2) := fun hf hall ↦ by
      have R := hr r (List.mem_of_getElem? hi)
      refine ⟨fun j hj ↦ (hx.rd_wr hb (R.2.2 j hj)).2 hf, fun j r' hj hr' ↦ ?_⟩
      rw [List.getElem?_map, Option.map_eq_some_iff] at hr'
      obtain ⟨r', hj', rfl⟩ := hr'
      have := (hall j (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hj').1)).resolve_left (Ne.symm hj)
      rw [e hj'] at this
      exact hx.apart hb R (hr r' (List.mem_of_getElem? hj')) (Ne.symm this)
    cases hκ : r.1 with
    | fix => rw [hκ] at hk; exact .inl (by simpa using hk)
    | sav => rw [hκ] at hk; cases hk
    | _ =>
      refine .inr (other (by rw [hκ]; decide) fun j hj ↦ ?_)
      rw [hκ] at hk ⊢
      have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).2 j (List.mem_range.2 hj)
      simpa using this

/-- **`Mem` after a walk**, and the kinds in which it does not write. -/
theorem Mem.walk (hx : x.Ok WInv) (hb : BufO x bs p) {m m' : MachineData} (h : Mem x p l m.dmem) {rs : List (Kd × BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    (hr : AllOf (Rg x p) ((.loc, x.B, x.F) :: rs)) (hwf : (wenv m ((x.B, x.F) :: rs.map (·.2)) ro ret).WFRo) {S : SState}
    (hm : Match (wenv m ((x.B, x.F) :: rs.map (·.2)) ro ret) S m') {lim : List (Nat × Nat × Nat)} (hl : writesWithin S lim = true)
    (hz : limOk ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2)) lim l' = true) (hsub : ∀ w ∈ l', w ∈ l) (hlF : ∀ w ∈ l', w.1 + 8 ≤ x.F) :
    Mem x p l' m'.dmem ∧ ∀ κ, spares ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2)) lim κ = true → ∀ q, x.In p κ q → m'.dmem.get? q = m.dmem.get? q := by
  have hr : ∀ r ∈ (.loc, x.B, x.F) :: rs, Rg x p r := fun r h ↦ mem_of_allOf hr h
  -- the region of a write
  have reg : ∀ {z : Nat × Nat × Nat} {b : BitVec 64} {n : Nat}, ((x.B, x.F) :: rs.map (·.2))[z.1]? = some (b, n) →
      ∃ κ, Rg x p (κ, b, n) ∧ ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2))[z.1]? = some (κ, n) := fun {z b n} hg ↦ by
    have hg : (((.loc, x.B, x.F) :: rs).map (·.2))[z.1]? = some (b, n) := hg
    rw [List.getElem?_map, Option.map_eq_some_iff] at hg
    obtain ⟨r, h1, h2⟩ := hg
    refine ⟨r.1, by have := hr r (List.mem_of_getElem? h1); rw [show r = (r.1, b, n) from Prod.ext rfl h2] at this; exact this, ?_⟩
    show (((.loc, x.B, x.F) :: rs).map fun r ↦ (r.1, r.2.2))[z.1]? = _
    rw [List.getElem?_map, h1]
    exact congrArg (fun y : BitVec 64 × Nat ↦ some (r.1, y.2)) h2
  have hz := fun z h ↦ List.all_eq_true.1 hz z h
  have size : ∀ {z : Nat × Nat × Nat} {κ : Kd} {n : Nat}, z ∈ lim → ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2))[z.1]? = some (κ, n) → z.2.2 ≤ n ∧ κ ≠ .fix ∧ κ ≠ .sav :=
    fun {z κ n} hp hg ↦ by
      have := hz z hp
      rw [hg] at this
      cases κ <;> simp_all
  have kinds : ∀ κ, spares ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2)) lim κ = true → ∀ q, x.In p κ q → m'.dmem.get? q = m.dmem.get? q := fun κ hs q hq ↦
    Value.Win.byte hwf hm hl fun z hp b n hg i _ h2 e ↦ by
      obtain ⟨κ', R, hκ⟩ := reg hg
      have := List.all_eq_true.1 hs z hp
      rw [hκ] at this
      exact of_decide_eq_true this (hx.one hb (R.2.2 i (Nat.lt_of_lt_of_le h2 (size hp hκ).1)) (e ▸ hq))
  have fs : ∀ κ, κ = .fix ∨ κ = .sav → spares ((.loc, x.F) :: rs.map fun r ↦ (r.1, r.2.2)) lim κ = true := fun κ hκ ↦ List.all_eq_true.2 fun z hp ↦ by
    split
    · next κ' n hg =>
      have := size hp hg
      refine decide_eq_true fun e ↦ ?_
      rcases hκ with rfl | rfl
      · exact this.2.1 e
      · exact this.2.2 e
    · rfl
  refine ⟨h.step (hm.kept_ro hwf) (fun κ hκ ↦ kinds κ (fs κ hκ)) hsub fun w hw i hi ↦ ?_, kinds⟩
  have hF := hlF w hw
  have nw := hx.loc_nw
  unfold NoWrap at nw
  refine Value.Win.byte hwf hm hl fun z hp b n hg j h1 h2 e ↦ ?_
  obtain ⟨κ', R, hκ⟩ := reg hg
  have hs := size hp hκ
  have hloc := hx.one hb (R.2.2 j (Nat.lt_of_lt_of_le h2 hs.1)) (show x.In p .loc (b + BitVec.ofNat 64 j) from e ▸ LibcWitness.inRange_ofNat (show w.1 + i < x.F by omega) (by omega))
  have hloc : κ' = .loc := hloc
  subst hloc
  have this := hz z hp
  rw [hκ] at this
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
  obtain ⟨⟨h0, h3⟩, h4⟩ := this
  rw [h0] at hg hκ
  cases hg
  have h4 := h4 w hw
  have e1 := congrArg BitVec.toNat e
  rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e1
  omega

/-- **`Mem` after a call** whose writes are its stack and bytes of the kinds `W`. -/
theorem Mem.call (hx : x.Ok WInv) (hb : BufO x bs p) {m : MachineData} (h : Mem x p l d) (hrsp : rspOf m = x.B) {n : Nat} (hn : n ≤ 4816 + x.S') (hk : Kept d d')
    {κ : Kd} (hκ : κ = .slot ∨ κ = .buf ∨ κ = .tab) {D : BitVec 64 → Prop} (hD : ∀ q, D q → x.In p κ q) (hs : SameOutside d d' fun q ↦ D q ∨ scratch m n q)
    (hl : ∀ w ∈ l, w.1 + 8 ≤ x.F) : Mem x p l d' ∧ ∀ κ', κ' ≠ κ → ∀ q, x.In p κ' q → d'.get? q = d.get? q := by
  have kinds : ∀ κ', κ' ≠ κ → ∀ q, x.In p κ' q → d'.get? q = d.get? q := fun κ' hne q hq ↦ hs q fun h ↦
    h.elim (fun h ↦ hne (hx.one hb hq (hD q h))) (hx.kd_low hb hrsp hn hq)
  have nw := hx.loc_nw
  unfold NoWrap at nw
  refine ⟨h.step hk (fun κ' h' ↦ kinds κ' (by rcases h' with rfl | rfl <;> rcases hκ with rfl | rfl | rfl <;> decide)) (fun _ h ↦ h) fun w hw i hi ↦ ?_, kinds⟩
  exact kinds .loc (by rcases hκ with rfl | rfl | rfl <;> decide) _ (LibcWitness.inRange_ofNat (by have := hl w hw; omega) (by omega))

/-- **`Mem` after a call of the allocator.** -/
theorem Mem.back (hx : x.Ok WInv) (hb : BufO x bs p) {st st' : MachineState} (h : Mem x p l st.data.dmem) (hrsp : rspOf st.data = x.B)
    (hc : CallBack x.S x.S' x.RN x.WN x.m0 bs (fun _ ↦ False) st st') (hl : ∀ w ∈ l, w.1 + 8 ≤ x.F) :
    Mem x p l st'.data.dmem ∧ ∀ κ q, x.In p κ q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have kinds : ∀ κ q, x.In p κ q → st'.data.dmem.get? q = st.data.dmem.get? q := fun κ q hq ↦
    hc.mem q (hx.rd_wr hb hq).1 (hx.kd_low hb hrsp (by omega) hq) id
  have nw := hx.loc_nw
  unfold NoWrap at nw
  refine ⟨⟨fun κ q hq ↦ by rw [kinds κ q hq]; exact h.map κ q hq, fun q hq ↦ hc.mapped q (.inr (.inr (.inl hq))) (h.low q hq), fun q hq ↦ (kinds _ q hq).trans (h.fix q hq),
    fun i hi ↦ (h.sav i hi).of_agree fun j hj ↦ by rw [add_off]; exact kinds .sav _ (LibcWitness.inRange_ofNat (by omega) (by decide)),
    fun w hw ↦ (h.words w hw).of_agree fun i hi ↦ by rw [add_off]; exact kinds .loc _ (LibcWitness.inRange_ofNat (by have := hl w hw; omega) (by omega))⟩, kinds⟩

/-- `Mem` in a memory that agrees on the claim's own bytes, as after a pause. -/
theorem Mem.pause (hx : x.Ok WInv) (hb : BufO x bs p) (h : Mem x p l d) (hl : ∀ w ∈ l, w.1 + 8 ≤ x.F) (hd : ∀ q, x.rd bs q → d'.get? q = d.get? q) :
    Mem x p l d' ∧ ∀ κ q, x.In p κ q → d'.get? q = d.get? q := by
  have kinds : ∀ κ q, x.In p κ q → d'.get? q = d.get? q := fun κ q hq ↦ hd q (hx.rd_wr hb hq).1
  have nw := hx.loc_nw
  unfold NoWrap at nw
  refine ⟨⟨fun κ q hq ↦ by rw [kinds κ q hq]; exact h.map κ q hq, fun q hq ↦ by rw [hd q (.inr (.inr (.inl hq)))]; exact h.low q hq, fun q hq ↦ (kinds _ q hq).trans (h.fix q hq),
    fun i hi ↦ (h.sav i hi).of_agree fun j hj ↦ by rw [add_off]; exact kinds .sav _ (LibcWitness.inRange_ofNat (by omega) (by decide)),
    fun w hw ↦ (h.words w hw).of_agree fun i hi ↦ by rw [add_off]; exact kinds .loc _ (LibcWitness.inRange_ofNat (by have := hl w hw; omega) (by omega))⟩, kinds⟩

/-- A word of the job's memory. -/
theorem Mem.rd (hx : x.Ok WInv) (h : Mem x p l d) {a : BitVec 64} {n v : Nat} (hw : WordAt x.e a n v) (hr : ∀ i < n, PassRd x.E x.R x.WRd (a + BitVec.ofNat 64 i)) :
    WordAt d a n v :=
  hw.of_agree fun i hi ↦ (h.fix _ (.inl (.inl (hr i hi)))).trans (hx.same _ (.inl (hr i hi)))

theorem Mem.num (hx : x.Ok WInv) (h : Mem x p l d) : WordAt d (x.tb + addrOf workerIdDtpoffLabel) 8 x.c.worker :=
  hx.num.word.of_agree fun i hi ↦ h.fix _ (.inl (.inr ⟨trivial, LibcWitness.inRange_ofNat hi (by decide)⟩))

theorem Mem.got (hx : x.Ok WInv) (h : Mem x p l d) {g : Label} (hl : g ∈ runtimeSyms) (hne : g ≠ "__tls_get_addr") :
    WordAt d (gotAddr g) 8 (Kraken.label! g).toBitVec.toNat :=
  (hx.got.1 g hl).1.of_agree fun i hi ↦ h.fix _ (.inr ⟨g, hl, hne, LibcWitness.inRange_ofNat hi (by decide)⟩)

/-- A word of the locals that a walk loads. -/
theorem Mem.load {m : MachineData} (h : Mem x p l m.dmem) {o : Nat} {v : BitVec 64} (hp : (o, v) ∈ l) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} :
    (Sym.load 0 o 8).eval (wenv m ((x.B, x.F) :: rs) ro ret) = v :=
  ldW (env := wenv m ((x.B, x.F) :: rs) ro ret) (r := 0) (b := x.B) rfl (h.words (o, v) hp)

/-! ## The slot and the table -/

theorem SlotAt.agree {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} (hx : x.Ok WInv) (h : SlotAt x a v d) (hd : ∀ q, x.In p .slot q → d'.get? q = d.get? q) : SlotAt x a v d' := by
  have ln : ∀ {o : Nat}, o + 8 ≤ 640 → ∀ i < 8, d'.get? (slotAt x.L x.c.worker o + BitVec.ofNat 64 i) = d.get? (slotAt x.L x.c.worker o + BitVec.ofNat 64 i) := fun ho i hi ↦
    hd _ (slotAt_line (by omega))
  have hr := hx.rows
  have z : slotAt x.L x.c.worker 0 = x.sl := BitVec.add_zero _
  obtain ⟨h1, h2, h3, h4⟩ := h.holds
  have hp : 8 * (preWords x.L).length ≤ 24 := by unfold preWords; split <;> simp
  refine ⟨?_, ?_, fun j hj ↦ (h1 j hj).of_agree (ln (by omega)), h2.of_agree (ln (by omega)), h3.of_agree (ln (by omega)), fun n hn ↦ (h4 n hn).of_agree fun i hi ↦ ?_⟩
  · rw [← z, wordOf_congr (ln (by omega)), z]; exact h.full
  · rw [← h.ptr]
    unfold slotBuf Skip.wordAt
    rw [wordOf_congr (ln (by omega))]
  · have e : sumsAddr x.L x.c.worker + BitVec.ofNat 64 (8 * n) = slotAt x.L x.c.worker (x.L.rowsOff + 24 + 8 * n) := by
      unfold sumsAddr slotAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact ln (by omega) i hi

/-- Word `w` of row `j` of a task is among the table's bytes of the claim. -/
theorem row_in (hx : x.Ok WInv) {t j w i : Nat} (h1 : x.c.start ≤ t) (h2 : t < x.c.stop) (hj : j < x.M.n t) (hw : w < 4800) (hi : i < 8) :
    x.In p .tab (x.L.dst + BitVec.ofNat 64 (rowBytes * x.M.at_ t j + 8 * w) + BitVec.ofNat 64 i) := by
  refine ⟨t, h1, h2, ?_⟩
  have ht := hx.task_lt h2
  have hb := hx.inp.dstNw
  have hl := x.M.at_le hx.inp.group.1 hx.inp.tasks ht
  have h5 : rowBytes * (x.M.at_ t 0 + j + 1) ≤ rowBytes * (x.M.at_ t 0 + x.M.n t) := Nat.mul_le_mul_left _ (by omega)
  have h6 : rowBytes * (x.M.at_ t 0 + x.M.n t) ≤ rowBytes * (x.M.live * x.M.segments) := Nat.mul_le_mul_left _ hl
  have e : x.M.at_ t j = x.M.at_ t 0 + j := rfl
  unfold NoWrap at hb
  refine (hx.inp.taskOut_iff ht).2 ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, e, Sym.toNat_add_ofNat _ _ (by unfold rowBytes at *; omega)]
  unfold rowBytes at *
  omega

theorem RowsUpTo.agree (hx : x.Ok WInv) {t : Nat} (ht : t ≤ x.c.stop) (h : RowsUpTo x t d) (hd : ∀ q, x.In p .tab q → d'.get? q = d.get? q) : RowsUpTo x t d' :=
  fun u h1 h2 j hj w hw ↦ (h u h1 h2 j hj w hw).of_agree fun _ hi ↦ hd _ (row_in hx h1 (Nat.lt_of_lt_of_le h2 ht) hj hw hi)

end

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
