module

public import ProverX64V3Clmul.Trace.Append.Model
public import ProverX64V3Clmul.Trace.Append.Epilogue
public import ProverX64V3Clmul.Trace.Append.XorDispatch
public import ProverAsm.Model.Trace.Trace

/-!
# `RowSet::append`, whole (x86-64)

## The source rows as the model's

A part's `SET` rows sit in memory as Rust lays out `Srow` (`#[repr(C)]`, four `u32`s: `pc`, `fp`,
`r`, `bytecode_read`), each chunk's rows from `src p c`, and its offsets as `u32`s from `op p`
(`SrcRowsAt`). The bytes a dispatch writes for row `i` (`SrcRow`: the source row with its
`bytecode_read` advanced by its pc's offset) are then the encoding `encS` of the model's appended
row `rowAt` (`srow_bytes_model`), the hypothesis `appendPost_model` takes.

## The six tables, chained

`append_chain` composes the function's phases: the prologue (`prologue_spec`) to the `XOR` table's
tasks; the `XOR` table's dispatch (`xor_dispatch`) and the others' (`TableDispatch`: `mul_dispatch`,
..., `kec_dispatch`); from a dispatch's end (`drain`'s call or the inline path) to its join's end
(`.LBB507_311` for `SET`, `BJoin`); the step from there to the next table's dispatch
(`between_spec`); the `KECCAK` table's tail to the return (`epilogue_spec`). Named hypotheses: from
each dispatch's end to its join's end (`HJoinX`, `HJoin`: `drain`'s run and the join, or the inline
path), the next dispatch's hypotheses at the step's end (`HLink`), and the epilogue's at the `KECCAK`
join's end (`HTail`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Model.Trace ProverAsm.Model.Trace.Rows
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The source rows as the model's -/

/-- An `Srow`'s `u32`s in Rust's order. -/
def srowField (r : Srow) : Nat → UInt32
  | 0 => r.pc
  | 1 => r.fp
  | 2 => r.r
  | _ => r.bytecodeRead

/-- **An `Srow`'s 16 bytes**, as Rust lays it out: `pc`, `fp`, `r`, `bytecode_read`, each a
little-endian `u32`. -/
def encS (r : Srow) (b : Nat) : UInt8 := u32Byte (srowField r (b / 4)).toNat (b % 4)

/-- **The parts' `SET` rows and offsets in memory** `d`: chunk `c` of part `p`'s row `j` the 16
bytes `encS` of the model's row from `src p c + 16 j`; part `p`'s offsets the model's, `u32`s from
`op p`. -/
structure SrcRowsAt (Q : Parts) {β : Type} (parts : List (β × Array UInt32)) (rows : β → Rows Srow)
    (src : Nat → Nat → BitVec 64) (d : DataMem) : Prop where
  rows : ∀ p (hp : p < parts.length) c (hc : c < (rows parts[p].1).chunks.size) j
    (hj : j < (rows parts[p].1).chunks[c].size), ∀ b < 16,
    d.get? (src p c + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 b) =
      some (encS (rows parts[p].1).chunks[c][j] b)
  ol : ∀ p (hp : p < parts.length), Q.ol p = parts[p].2.size
  offs : ∀ p (hp : p < parts.length) k (hk : k < parts[p].2.size),
    WordAt d (Q.op p + BitVec.ofNat 64 (4 * k)) 4 parts[p].2[k].toNat

theorem srowField_advance_lt (o : Array UInt32) (r : Srow) {k : Nat} (hk : k < 3) :
    srowField (Row.advance o r) k = srowField r k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem srowField_advance_3 (o : Array UInt32) (r : Srow) :
    srowField (Row.advance o r) 3 = r.bytecodeRead + o.getD r.pc.toNat 0 := rfl

/-- A `u32` word of four bytes `u32Byte w i` is `w`. -/
theorem wordAt_u32 {d : DataMem} {a : BitVec 64} {v w : Nat} (hv : WordAt d a 4 v) (hw : w < 2 ^ 32)
    (h : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (u32Byte w i)) : v = w :=
  hv.2.symm.trans (wordAt_of_digits (by simpa using hw) h).2

theorem add_ofNat_16 (a : BitVec 64) (j o : Nat) :
    a + BitVec.ofNat 64 (RowKind.srow.size * j) + BitVec.ofNat 64 o =
      a + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o := rfl

/-- **A source row's bytes, as the model's**: the bytes `SrcRow` gives row `j` of chunk `c` of part
`p` are the encoding of the model's row advanced by its part's offsets. -/
theorem srcRow_enc {Q : Parts} {β : Type} {parts : List (β × Array UInt32)} {rows : β → Rows Srow}
    {start : Nat} {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8} {d : DataMem}
    (hm : SrcRowsAt Q parts rows src d) {p c j : Nat} (hp : p < parts.length)
    (hc : c < (rows parts[p].1).chunks.size) (hj : j < (rows parts[p].1).chunks[c].size)
    (h : SrcRow .srow Q start src bytes d p c j) :
    ∀ b < RowKind.srow.size, bytes (start + Q.rowsBefore p c + j) b =
      encS (Row.advance parts[p].2 (rows parts[p].1).chunks[c][j]) b := by
  obtain ⟨pc, br, off, hpc, hbr, hlt, hoff, hb⟩ := h
  set row := (rows parts[p].1).chunks[c][j]
  have hrow := hm.rows p hp c hc j hj
  have hpcE : pc = row.pc.toNat := wordAt_u32 hpc row.pc.toNat_lt fun i hi ↦ by
    have := hrow (0 + i) (by omega)
    rw [show RowKind.srow.pcOff = 0 from rfl, show RowKind.srow.size = 16 from rfl, add_ofNat_add_ofNat]
    rw [this]
    show some (u32Byte (srowField row ((0 + i) / 4)).toNat ((0 + i) % 4)) = _
    rw [show (0 + i) / 4 = 0 by omega, show (0 + i) % 4 = i by omega]
    rfl
  have hbrE : br = row.bytecodeRead.toNat := wordAt_u32 hbr row.bytecodeRead.toNat_lt fun i hi ↦ by
    have := hrow (12 + i) (by omega)
    rw [show RowKind.srow.brOff = 12 from rfl, show RowKind.srow.size = 16 from rfl, add_ofNat_add_ofNat]
    rw [this]
    show some (u32Byte (srowField row ((12 + i) / 4)).toNat ((12 + i) % 4)) = _
    rw [show (12 + i) / 4 = 3 by omega, show (12 + i) % 4 = i by omega]
    rfl
  have hol := hm.ol p hp
  have hpcl : row.pc.toNat < parts[p].2.size := by rw [← hpcE, ← hol]; exact hlt
  have hoffE : off = parts[p].2[row.pc.toNat].toNat := by
    rw [hpcE] at hoff
    exact hoff.2.symm.trans (hm.offs p hp _ hpcl).2
  intro b hb16
  rw [hb b hb16]
  have h16 : RowKind.srow.size = 16 := rfl
  have h12 : RowKind.srow.brOff = 12 := rfl
  rw [h12]
  split
  · next hbr12 =>
    simp only [encS]
    rw [show b / 4 = 3 by omega, srowField_advance_3, show b % 4 = b - 12 by omega, UInt32.toNat_add,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpcl, Option.getD_some, hbrE, hoffE]
  · next hbr12 =>
    rw [h16] at hb16
    have := hrow b hb16
    rw [show RowKind.srow.size = 16 from rfl] at *
    rw [this, Option.getD_some]
    simp only [encS]
    rw [srowField_advance_lt _ _ (by omega)]

/-! ### Every appended row is some chunk's -/

/-- A row between consecutive ranges' first start and the `n`-th start is in one of the first `n`
ranges. -/
theorem consecutive_cover {pos len : Nat → Nat} (hc : Consecutive pos len) {i : Nat} (h0 : pos 0 ≤ i) :
    ∀ n, i < pos n → ∃ t < n, pos t ≤ i ∧ i < pos t + len t
  | 0, h => absurd h (by omega)
  | n + 1, h => by
    by_cases hi : i < pos n
    · obtain ⟨t, ht, h1, h2⟩ := consecutive_cover hc h0 n hi
      exact ⟨t, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, by rw [← hc n]; exact h⟩

theorem tasksOf_getElem {α : Type} : ∀ (s : Nat) (bs : List (Array α × Array UInt32)) (t : Nat)
    (ht : t < (tasksOf s bs).length) (b : Array α × Array UInt32), bs[t]? = some b →
    (tasksOf s bs)[t].1 = b.1 ∧ (tasksOf s bs)[t].2.1 = b.2
  | _, [], _, ht, _, _ => by simp [tasksOf] at ht
  | s, (ch, o) :: bs, 0, _, b, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    simp [tasksOf]
  | s, (ch, o) :: bs, t + 1, ht, b, hb => by
    simp only [tasksOf, List.length_cons] at ht
    simp only [List.getElem?_cons_succ] at hb
    simp only [tasksOf, List.getElem_cons_succ]
    exact tasksOf_getElem (s + ch.size) bs t (by omega) b hb

/-- Task `(p, c)` is the block of chunk `c` of part `p` with its part's offsets. -/
theorem PartsModel.block_eq {α β : Type} {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows α}
    (h : PartsModel Q parts rows) {p c : Nat} (hp : p < parts.length) (hc : c < (rows parts[p].1).chunks.size) :
    (blocks parts rows)[Q.idx p c]? = some ((rows parts[p].1).chunks[c], parts[p].2) := by
  rw [blocks_eq_flatten, Parts.idx, h.chunksBefore p (Nat.le_of_lt hp)]
  have := getElem?_flatten_take (blockLists parts rows) (p := p) (c := c) (by simpa [blockLists])
    (by simpa [blockLists] using hc)
  rw [this]
  simp [blockLists]

/-- **The bytes the `SET` table's dispatch writes are the model's rows'**: under the parts as the
model's (`PartsModel`) and the source rows and offsets in memory (`SrcRowsAt`), the bytes `SrcRow`
gives every appended row, from the table's length `r.len` to past the last, are the encoding `encS`
of the model's appended row (`rowAt`): `appendPost_model`'s hypothesis. -/
theorem srow_bytes_model {β : Type} {Q : Parts} {parts : List (β × Array UInt32)} {rows : β → Rows Srow}
    (hP : PartsModel Q parts rows) (r : Rows Srow) {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8}
    {d : DataMem} (hm : SrcRowsAt Q parts rows src d)
    (hrows : ∀ p < Q.P, ∀ c < Q.nc p, ∀ j < Q.cl p c, SrcRow .srow Q r.len src bytes d p c j) :
    ∀ i, r.len ≤ i → i < r.len + total (blocks parts rows) → ∀ b < RowKind.srow.size,
      bytes i b = encS (rowAt (blocks parts rows) r.len i) b := by
  intro i hi0 hin b hb
  set bs := blocks parts rows
  have hn := hP.idx_eq r.len
  obtain ⟨-, h0, hN⟩ := tasks_consecutive r.len bs
  have hsz : (Rows.tasks r.len parts rows).1.size = (tasksOf r.len bs).length := by
    rw [tasks_eq, List.size_toArray]
  have hpos : ∀ t, Q.tpos r.len t = taskPos (tasksOf r.len bs) (r.len + total bs) t := hP.tpos_eq r.len
  obtain ⟨t, ht, h1, h2⟩ := consecutive_cover (Q.tpos_consecutive r.len)
    (show Q.tpos r.len 0 ≤ i by rw [hpos, h0]; exact hi0) (Q.idx Q.P 0)
    (by rw [hpos, hn, hsz, hN]; exact hin)
  obtain ⟨hpP, hcN, hidx⟩ := Q.task_ok ht
  set p := (Q.task t).1
  set c := (Q.task t).2
  have hp : p < parts.length := hP.P ▸ hpP
  have hc : c < (rows parts[p].1).chunks.size := hP.nc p hp ▸ hcN
  have htp : Q.tpos r.len t = r.len + Q.rowsBefore p c := by
    rw [← hidx]; exact Q.tpos_idx r.len hpP (Nat.le_of_lt hcN)
  have htl : Q.tlen t = Q.cl p c := by rw [← hidx]; exact Q.tlen_idx hpP hcN
  set j := i - Q.tpos r.len t
  have hj : j < Q.cl p c := by omega
  have hjc : j < (rows parts[p].1).chunks[c].size := hP.cl p hp c hc ▸ hj
  have hij : i = r.len + Q.rowsBefore p c + j := by omega
  rw [hij, srcRow_enc hm hp hc hjc (hrows p hpP c hcN j hj) b hb]
  -- The model's row `i`: task `t`'s row `j`.
  have hbt := hP.block_eq hp hc
  rw [hidx] at hbt
  have htl' : t < (tasksOf r.len bs).length := by rw [← hsz, ← hn]; exact ht
  obtain ⟨e1, e2⟩ := tasksOf_getElem r.len bs t htl' _ hbt
  have e3 : (tasksOf r.len bs)[t].2.2 = r.len + Q.rowsBefore p c := by
    rw [← htp, hpos]
    simp [taskPos, List.getElem?_eq_getElem htl']
  have key := rowAt_task r.len bs t htl' j (by rw [e1]; exact hjc)
  revert key e1 e2 e3
  generalize (tasksOf r.len bs)[t] = x
  obtain ⟨x1, x2, x3⟩ := x
  intro e1 e2 e3 key
  simp only at e1 e2 e3
  subst e1 e2 e3
  rw [key]

end

/-! ## The six tables, chained -/

namespace Tbl

@[expose] public section

/-- The table's step from its join to the next table (`KECCAK`'s none: its tail is the function's). -/
def bt : Tbl → BTab
  | xor => xorBT | mul => mulBT | set => setBT | deref => derefBT | jump => jumpBT | kec => setBT

/-- Where the table's join ends (`.LBB507_311` for `SET`, `.LBB507_634` for `KECCAK`). -/
def jOff : Tbl → Nat
  | xor => b119Offset | mul => b250Offset | set => b381Offset | deref => b511Offset | jump => b641Offset
  | kec => b773Offset

end

theorem bt_ok : ∀ tb : Tbl, tb ≠ kec → tb.bt.Ok
  | xor, _ => xorBT_ok | mul, _ => mulBT_ok | set, _ => setBT_ok | deref, _ => derefBT_ok
  | jump, _ => jumpBT_ok | kec, h => absurd rfl h

theorem bt_H : ∀ tb : Tbl, tb ≠ kec → tb.bt.H = tb.H
  | xor, _ => rfl | mul, _ => rfl | set, _ => rfl | deref, _ => rfl | jump, _ => rfl | kec, h => absurd rfl h

theorem bt_off : ∀ tb : Tbl, tb ≠ kec → tb.bt.off = tb.jOff
  | xor, _ => rfl | mul, _ => rfl | set, _ => rfl | deref, _ => rfl | jump, _ => rfl | kec, h => absurd rfl h

end Tbl

@[expose] public section

section
variable [Host] {K0 : Nat} {rt : Runtime} {S Sw Sd : Nat}

/-- **At a table's join's end** (`Tbl.jOff`): what `between_spec` takes (`BHyp`) for the table's
`Rows`. -/
def BJoin (tb : Tbl) (K0 : Nat) (rt : Runtime) (S : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (K0 + tb.jOff) ∧ ∃ σ X, X.H = tb.H ∧ BHyp rt S σ X st.data

/-- **At the next table's dispatch**, after `between_spec`: from the join's end `m` (`BHyp`), the
step's memory and runtime (`BAt`). -/
def BNext (tb : Tbl) (K0 : Nat) (rt : Runtime) (S : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (K0 + tb.bt.nxt) ∧ ∃ σ X m, X.H = tb.H ∧ BHyp rt S σ X m ∧
    BAt rt S σ X m X.Freed (X.liveAfter σ.live) st.data

/-- A table's dispatch's ghosts: what `TableDispatch` quantifies over. -/
structure DGhost where
  m0 : MachineData
  F : BitVec 64
  K : BitVec 64 → Prop
  Z : BitVec 64 → Prop
  Kr : BitVec 64 → Prop
  B : List (BitVec 64 × Nat)
  Q : Parts
  start : Nat
  tls : BitVec 64
  sf : BitVec 64
  c0 : Nat
  cp0 : Nat → BitVec 64
  hc0 : VecHdr
  src : Nat → Nat → BitVec 64
  bytes : Nat → Nat → UInt8
  cell : BitVec 64
  T : Nat
  w0 : Nat
  σE : RtState

/-- **At a table's dispatch's entry** (`TEntry`), with `TableDispatch`'s hypotheses about the entry
`g.m0`. -/
def DEntry (tb : Tbl) (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) (g : DGhost) (st : MachineState) : Prop :=
  THyp tb.H S g.m0 g.F g.K g.Z g.B g.Q g.start ∧
    RTab tb g.m0 g.Kr g.Z g.B g.start (g.sf + BitVec.ofNat 64 tb.H) g.c0 g.cp0 g.hc0 ∧
    JobSrc tb g.m0 g.B g.Q g.start g.hc0 g.c0 g.cp0 g.src g.bytes ∧
    PubEntry tb S Sw Sd g.F g.tls g.cell g.T g.w0 g.σE g.Kr g.m0.dmem ∧
    TEntry tb (K0 + tb.tOff) rt S g.m0 g.F g.K g.Z g.B g.Q g.start g.tls g.sf st

/-- **From a dispatch's end to its join's end** (`drain`'s run and the join, `set_after_drain` for
`SET`; or the inline path, `set_inline`). -/
def HJoin (tb : Tbl) (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) : Prop :=
  ∀ (g : DGhost) (st : MachineState), DEnd tb K0 rt S Sw Sd g.m0 g.F g.K g.Z g.Kr g.B g.Q g.start g.tls g.sf g.c0 g.cp0 g.hc0 g.src g.bytes
    g.cell g.T g.w0 st → Eventually (step1 Host.exe) (fun st' ↦ BJoin tb K0 rt S st' ∨ AtStop st') st

/-- **The next table's dispatch's hypotheses** from the step's end. -/
def HLink (tb tb' : Tbl) (K0 : Nat) (rt : Runtime) (S Sw Sd : Nat) : Prop :=
  ∀ st, BNext tb K0 rt S st → ∃ g : DGhost, DEntry tb' K0 rt S Sw Sd g st

/-- **A table's join's end to the next table's**: `between_spec`, the next table's dispatch
(`TableDispatch`), its end to its join's end (`HJoin`). -/
theorem join_next (hcode : Placed code K0) (hfree : FreeSpec rt S)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hwake : FutexWakeSpec Sw)
    {tb tb' : Tbl} (hk : tb ≠ .kec) (hdisp : TableDispatch tb')
    (hlink : HLink tb tb' K0 rt S Sw Sd) (hjoin : HJoin tb' K0 rt S Sw Sd) {st : MachineState}
    (h : BJoin tb K0 rt S st) :
    Eventually (step1 Host.exe) (fun st' ↦ BJoin tb' K0 rt S st' ∨ AtStop st') st := by
  obtain ⟨hpc, σ, X, hH, hb⟩ := h
  refine Eventually.bind (between_spec hfree (tb.bt_ok hk) hcode (by rw [hH, tb.bt_H hk]) hb
    (by rw [hpc, tb.bt_off hk])) fun st1 ⟨hpc1, hat⟩ ↦ ?_
  obtain ⟨g, hy, ht, hj, he, hen⟩ := hlink st1 ⟨hpc1, σ, X, st.data, hH, hb, hat⟩
  exact Eventually.bind (hdisp hcode hgrow hmal hres hwake hy ht hj he hen) fun st2 h2 ↦ hjoin g st2 h2

/-- `Eventually`, a stop kept. -/
theorem stop_bind {P R : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun st' ↦ P st' ∨ AtStop st') st)
    (k : ∀ st', P st' → Eventually (step1 Host.exe) (fun st'' ↦ R st'' ∨ AtStop st'') st') :
    Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ AtStop st') st :=
  Eventually.bind h fun st' h' ↦ h'.elim (k st') fun hs ↦ .done _ (.inr hs)

/-- **What the epilogue takes at the `KECCAK` join's end**: its `BHyp` (from `BJoin`), the entry
`m0`'s saved words in the frame at bytes the step keeps, the frame through the return address not
wrapping, RSP at `m0` the return address's slot. -/
def HTail (K0 : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) : Prop :=
  ∀ st, BJoin .kec K0 rt S st → ∃ σ X, X.H = 160 ∧ BHyp rt S σ X st.data ∧ PSaved X.F m0 st.data.dmem ∧
    (∀ q, upper X.F q → BKeep σ X S st.data q ∧ ¬ X.W q) ∧ X.F.toNat + 224 ≤ 2 ^ 64 ∧
    rspOf m0 = slot X.F 216

/-- **`RowSet::append`, whole**: from the function's entry `m0` (`ProHyp`), with the `XOR` table's
dispatch's hypotheses about `m0`, under the runtime's contracts the dispatches call (`grow_one`,
`malloc`, `do_reserve_and_handle`, the futex wake, `__tls_get_addr`, `free`), the prologue, the six
dispatches (`xor_dispatch`, `mul_dispatch`, ..., `kec_dispatch`), the steps between them
(`between_spec`) and the epilogue (`epilogue_spec`) take the machine to `m0`'s return address, RSP 8
above `m0`'s, the callee-saved registers `m0`'s; or to a stop. The named hypotheses `HJoinX`, `HJoin`
(each dispatch's end to its join's end), `HLink` (the next dispatch's hypotheses) and `HTail` (the
epilogue's) are the parts not yet proved here. -/
theorem append_chain (hcode : Placed code K0) {tbk : BitVec 64}
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hwake : FutexWakeSpec Sw)
    (htls : TlsGetAddrSpec rt Sw tbk) (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec rt S)
    {m0 : MachineData} {σ : RtState} {F sf : BitVec 64} {Q : Parts} {start : Nat}
    {K Z Kr : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {c0 : Nat} {cp0 : Nat → BitVec 64}
    {hc0 : VecHdr} {src : Nat → Nat → BitVec 64} {bytes : Nat → Nat → UInt8} {cell : BitVec 64}
    {T w0 : Nat} {σE : RtState}
    (hpro : ProHyp rt S σ F sf Q start K Z B m0)
    (hy : THyp Tbl.xor.H S m0 F K Z B Q start)
    (ht : RTab .xor m0 Kr Z B start (sf + BitVec.ofNat 64 Tbl.xor.H) c0 cp0 hc0)
    (hj : JobSrc .xor m0 B Q start hc0 c0 cp0 src bytes)
    (he : PubEntry .xor S Sw Sd F (xorIt tbk) cell T w0 σE Kr m0.dmem) (hx : XTls Kr m0.dmem)
    (hJoinX : ∀ st, XEnd K0 rt S Sw Sd m0 F K Z Kr B Q start (ProHyp.tls0 F m0) sf tbk c0 cp0 hc0 src bytes
      cell T w0 st → Eventually (step1 Host.exe) (fun st' ↦ BJoin .xor K0 rt S st' ∨ AtStop st') st)
    (hJ : ∀ tb, tb ≠ .xor → HJoin tb K0 rt S Sw Sd)
    (hL1 : HLink .xor .mul K0 rt S Sw Sd) (hL2 : HLink .mul .set K0 rt S Sw Sd)
    (hL3 : HLink .set .deref K0 rt S Sw Sd) (hL4 : HLink .deref .jump K0 rt S Sw Sd)
    (hL5 : HLink .jump .kec K0 rt S Sw Sd) (hTail : HTail K0 rt S m0)
    {st : MachineState} (hst : st.data = m0) (hpc : st.pc = Host.addrOf (K0 + Tbl.xor.tOff + 0)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg m0 r) ∧ st'.data.df = false) ∨ AtStop st') st := by
  have step : ∀ {tb tb' : Tbl}, tb ≠ .kec → tb' ≠ .xor → TableDispatch tb' →
      HLink tb tb' K0 rt S Sw Sd → ∀ st, BJoin tb K0 rt S st →
      Eventually (step1 Host.exe) (fun st' ↦ BJoin tb' K0 rt S st' ∨ AtStop st') st :=
    fun hk hx' hd hl st h ↦ join_next hcode hfree hgrow hmal hres hwake hk hd hl (hJ _ hx') h
  refine Eventually.bind (prologue_spec hcode hpro hst hpc) fun st1 h1 ↦ ?_
  refine stop_bind (Eventually.bind (xor_dispatch hcode hgrow hmal hres hwake htls hplt hy ht hj he hx h1.1)
    hJoinX) fun st2 h2 ↦ ?_
  refine stop_bind (step (by decide) (by decide) mul_dispatch hL1 st2 h2) fun st3 h3 ↦ ?_
  refine stop_bind (step (by decide) (by decide) set_dispatch hL2 st3 h3) fun st4 h4 ↦ ?_
  refine stop_bind (step (by decide) (by decide) deref_dispatch hL3 st4 h4) fun st5 h5 ↦ ?_
  refine stop_bind (step (by decide) (by decide) jump_dispatch hL4 st5 h5) fun st6 h6 ↦ ?_
  refine stop_bind (step (by decide) (by decide) kec_dispatch hL5 st6 h6) fun st7 h7 ↦ ?_
  obtain ⟨σ7, X7, hH7, hb7, hsv7, hup7, hFn7, hrsp7⟩ := hTail st7 h7
  exact (epilogue_spec hfree hcode hH7 hb7 h7.1 hrsp7 hsv7 hup7 hFn7).mono fun st8 h8 ↦
    .inl ⟨h8.1, h8.2.1, h8.2.2.1, h8.2.2.2.1⟩

end

end

end ProverX64V3Clmul.Trace.Append
