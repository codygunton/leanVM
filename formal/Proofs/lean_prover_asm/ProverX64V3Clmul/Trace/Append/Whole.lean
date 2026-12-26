module

public import ProverX64V3Clmul.Trace.Append.Model
public import ProverX64V3Clmul.Trace.Append.Epilogue
public import ProverX64V3Clmul.Trace.Append.RowsStep
public import ProverX64V3Clmul.Trace.Append.Contract
public import ProverX64V3Clmul.Trace.Append.DLink
public import ProverX64V3Clmul.Trace.Append.JoinDrain
public import ProverAsm.Model.Trace.Trace
public import ProverAsm.Heavy

/-!
# `RowSet::append`, whole (x86-64)

## The source rows as the model's

A part's `SET` rows sit in memory as Rust lays out `Srow` (`#[repr(C)]`, four `u32`s: `pc`, `fp`,
`r`, `bytecode_read`), each chunk's rows from `src p c`, and its offsets as `u32`s from `op p`
(`SrcRowsAt`). The bytes a dispatch writes for row `i` (`SrcRow`: the source row with its
`bytecode_read` advanced by its pc's offset) are then the encoding `encS` of the model's appended
row `rowAt` (`srow_bytes_model`), the hypothesis `appendPost_model` takes.

## The six tables, chained

`chain_spec` composes the function's phases: the prologue (`prologue_spec`) to the `XOR` table's
tasks; the `XOR` table's dispatch (`xor_dispatch`) and the others' (`TableDispatch`: `mul_dispatch`,
..., `kec_dispatch`); from a dispatch's end (`drain`'s call or the inline path) to its join's end
(`.LBB507_311` for `SET`, `BJoin`; `HJoinX`, `HJoin`); the step from there to the next table's
dispatch (`join_next`). `append_spec` adds the `KECCAK` table's tail to the return
(`epilogue_spec`), with each join from `drain`'s contract and the table's trampoline's
(`hjoinX_spec`, `hjoin_spec`).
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

@[expose] public section

section
variable [Host] {K0 : Nat} {rt : Runtime} {S Sw Sd : Nat}

/-- `Eventually`, a stop kept. -/
theorem stop_bind {P R : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun st' ↦ P st' ∨ AtStop st') st)
    (k : ∀ st', P st' → Eventually (step1 Host.exe) (fun st'' ↦ R st'' ∨ AtStop st'') st') :
    Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ AtStop st') st :=
  Eventually.bind h fun st' h' ↦ h'.elim (k st') fun hs ↦ .done _ (.inr hs)

/-- **A table's join's end to the next table's**: `link_next`, the next table's dispatch
(`TableDispatch`), its end to its join's end (`HJoin`). -/
theorem join_next (hcode : Placed code K0) (hfree : FreeSpec rt S)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hwake : FutexWakeSpec Sw)
    {A : AGhost} {m0 : MachineData} (hpre : AppendPre rt S Sw Sd A m0)
    {tb : Tbl} (hk : tb ≠ .kec) (hdisp : TableDispatch tb.next)
    (hjoin : HJoin tb.next K0 rt S Sw Sd A m0) {st : MachineState} (h : BJoinA tb K0 rt S A m0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ BJoinA tb.next K0 rt S A m0 st' ∨ AtStop st') st :=
  Eventually.bind (link_next hcode hfree hpre hk h) fun st1 ⟨σ, hl, ha, hT, hy, ht, hj, he, hkp, hen⟩ ↦
    Eventually.bind (hdisp hcode hgrow hmal hres hwake hy ht hj he hkp hen) fun st2 h2 ↦
      (hjoin hpre σ st1 st2 hl hT ⟨hy, ht, hj, he, hkp, hen⟩ h2).mono fun _ h3 ↦
        h3.imp_left fun h3 ↦ ⟨σ, st1.data.dmem, ha, hT, h3⟩

/-- **`RowSet::append` to its last table's join**: from the function's entry `m0` with its
precondition, the prologue (`prologue_spec`), the `XOR` table's dispatch (`xor_dispatch`) and its
join (`HJoinX`), then for each other table the step to it and its dispatch and join (`join_next`),
reach the `KECCAK` table's join's end, with what the tables before it have appended (`BJoinA`), or a
stop. -/
theorem chain_spec (hcode : Placed code K0)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hwake : FutexWakeSpec Sw)
    {A : AGhost} (htls : TlsGetAddrSpec rt Sw A.tbk) (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec rt S)
    {m0 : MachineData} (hpre : AppendPre rt S Sw Sd A m0)
    (hJoinX : HJoinX K0 rt S Sw Sd A m0) (hJ : ∀ tb, tb ≠ .xor → HJoin tb K0 rt S Sw Sd A m0)
    {st : MachineState} (hst : st.data = m0) (hpc : st.pc = Host.addrOf (K0 + Tbl.xor.tOff + 0)) :
    Eventually (step1 Host.exe) (fun st' ↦ BJoinA .kec K0 rt S A m0 st' ∨ AtStop st') st := by
  have step : ∀ {tb : Tbl}, tb ≠ .kec → TableDispatch tb.next → ∀ st, BJoinA tb K0 rt S A m0 st →
      Eventually (step1 Host.exe) (fun st' ↦ BJoinA tb.next K0 rt S A m0 st' ∨ AtStop st') st :=
    fun {tb} hk hd st h ↦ join_next hcode hfree hgrow hmal hres hwake hpre hk hd
      (hJ _ (by cases tb <;> simp_all [Tbl.next])) h
  refine Eventually.bind (prologue_spec hcode hpre.pro hst hpc) fun st1 h1 ↦ ?_
  obtain ⟨hcut, hsv, hw, hk, hso⟩ := h1
  have hlast : WordAt st1.data.dmem (slot A.F 128) 8 (A.Q0.ent A.Q0.P).toNat := by
    rcases hcut with ⟨_, _, _, _, _, hfr, _⟩ | ⟨_, _, _, _, hfr, _⟩
    · exact hfr.last
    · exact hfr.last
  have hl0 := hpre.link0 hk hso hsv hw hlast
  obtain ⟨hmap0, hgs0⟩ := hpre.pro_end hk hso
  obtain ⟨hT0, ha0⟩ := hpre.todo0 hl0 hso
  have harr0 : 2 ≤ A.T → ∀ q, InRange A.wp (workerBytes * A.T) q → m0.dmem.get? q = st1.data.dmem.get? q :=
    fun h2 q hq ↦ (hso q (hpre.k_off (hpre.pool_kd h2 .xor (.inl ⟨h2, .inr (.inl hq)⟩))).1).symm
  refine stop_bind (P := BJoinA .xor K0 rt S A m0) (Eventually.bind
    (xor_dispatch hcode hgrow hmal hres hwake htls hplt (hpre.thyp .xor)
    (hpre.rtab .xor) (hpre.job .xor) (hpre.pub .xor) (fun _ hq ↦ hpre.kp0 .xor hq) hpre.xtls hcut) fun st2 h2 ↦
      (hJoinX hpre _ st2 hl0 harr0 hmap0 hgs0 hT0 h2).mono fun _ h3 ↦
        h3.imp_left fun h3 ↦ ⟨A.σ0, st1.data.dmem, ha0, hT0, h3⟩)
    fun st2 h2 ↦ ?_
  refine stop_bind (step (tb := .xor) (by decide) mul_dispatch st2 h2) fun st3 h3 ↦ ?_
  refine stop_bind (step (tb := .mul) (by decide) set_dispatch st3 h3) fun st4 h4 ↦ ?_
  refine stop_bind (step (tb := .set) (by decide) deref_dispatch st4 h4) fun st5 h5 ↦ ?_
  refine stop_bind (step (tb := .deref) (by decide) jump_dispatch st5 h5) fun st6 h6 ↦ ?_
  exact step (tb := .jump) (by decide) kec_dispatch st6 h6

/-- **`RowSet::append`'s run** (`RowSetAppendRun`), under the runtime's contracts the
dispatches call (`grow_one`, `malloc`, `do_reserve_and_handle`, the futex wake, `__tls_get_addr`,
`free`, `drain`) and each table's trampoline's (`TblJob`): `chain_spec` to the `KECCAK` table's join,
each dispatch's end to its join's end by `hjoinX_spec` and `hjoin_spec`, then the epilogue
(`epilogue_spec`), whose frees and writes keep the run's frame (`run_step`) and complete the last
table (`AppendPre.appended_step`). -/
theorem append_spec (hcode : Placed code K0)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hwake : FutexWakeSpec Sw)
    {tbk cell : BitVec 64} {off : Nat} (htls : TlsGetAddrSpec rt Sw tbk) (hplt : PltJmp "__tls_get_addr")
    (hfree : FreeSpec rt S) (hdr : DrainSpecRaceFree rt Sd cell off)
    (hjob : ∀ A : AGhost, A.tbk = tbk → ∀ tb, TblJob rt Sd A tb) :
    RowSetAppendRun rt S Sw Sd tbk cell off := by
  intro A hA hcell hoff m0 hpre
  have hd : DrainSpecRaceFree rt Sd A.cell A.off := by
    rw [hcell, hoff]
    exact hdr
  have hentry : Kraken.label! rowSetAppendSym = Host.addrOf (K0 + Tbl.xor.tOff + 0) := hcode.label (j := 0) rfl
  rw [hentry]
  have hJX : HJoinX K0 rt S Sw Sd A m0 := hjoinX_spec hcode hd (hjob A hA .xor)
  have hJ : ∀ tb, tb ≠ .xor → HJoin tb K0 rt S Sw Sd A m0 := fun tb _ ↦ hjoin_spec tb hcode hd (hjob A hA tb)
  refine stop_bind (chain_spec hcode hgrow hmal hres hwake (hA ▸ htls) hplt hfree hpre hJX hJ rfl rfl)
    fun st7 ⟨σL, dS, haL, hTL, hpc7, σ7, X7, hH7, hXF, hXsf, hXtls, hb7, hl7, hW7, hWm7, hFr7, hc7, cp7, hs7, hr7,
      ht7⟩ ↦ ?_
  obtain ⟨hsv, hup, hFn, hrsp0⟩ := tail_hyps hpre hXF hb7 hl7 fun q h ↦ (hW7 q h).1
  refine (epilogue_spec hfree hcode hH7 hb7 hpc7 hrsp0 hsv hup hFn).mono
    fun st8 ⟨h1, h2, h4, h5, hmem, σ', hfr, hlive⟩ ↦ .inl ⟨h1, h2, ?_⟩
  obtain ⟨hkd, hsc, hsm, hos, hlk, hX⟩ :=
    run_step hpre hXF hb7 hl7 (fun q h ↦ (hW7 q h).2.2) (fun q h ↦ (hW7 q h).2.1.2) hWm7 hFr7 hfr hlive
  have happ := (hpre.appended_step hH7 hXF hXsf hXtls hb7 hl7 (fun q h ↦ (hW7 q h).2.2) hs7 hr7 ht7 haL hTL
    hfr hlive hmem).1
  have hfresh : ∀ q, A.FreshN (Tbl.kec.idx + 1) m0 q →
      A.σ0.own q ∨ (m0.dmem.get? q).isNone ∨ AppW A m0 q := by
    rintro q ((h | h | ⟨h2, i, hi, h⟩) | ⟨t, -, h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr ⟨h2, i, hi, .inr h⟩)))
    · exact .inr (.inr (.inl ⟨t, .inr (.inl h)⟩))
  have hlines : ∃ lines', (2 ≤ A.T → TlsScratch σ' A.T A.tbs A.off lines' st8.data.dmem) ∧
      (2 ≤ A.T → ∀ i < A.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
        A.FreshN (Tbl.kec.idx + 1) m0 q) := by
    by_cases h2 : 2 ≤ A.T
    · obtain ⟨lines, hts, -, hln⟩ := hsc h2
      exact ⟨lines, fun _ ↦ hts, fun _ ↦ hln⟩
    · exact ⟨A.lines0, fun h ↦ absurd h h2, fun h ↦ absurd h h2⟩
  obtain ⟨lines', hts, hln⟩ := hlines
  refine ⟨SavedRel.of h4 (Kept.toRel hkd), h5, σ', lines', ⟨⟨h4, hkd⟩, hfr.2.1, hfr.2.2.1, fun q hq ↦ ?_, fun q ho ↦ ?_,
    hfr.2.2.2.2.2.1, ⟨hfr.threads.1.trans hl7.thr.1, hfr.threads.2.trans hl7.thr.2⟩⟩, hos, hts, hlk,
    fun b hb hn q hq ↦ hl7.liveNew b (X7.mem_of_liveAfter (hlive ▸ hb)) hn q hq, happ,
    fun h2 ↦ hpre.pool_move h2 hl7 hfr.1 (hX h2) hsm, hln⟩
  · by_cases hit : InRange A.it 1 q
    · rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hit, hpre.it0, ← hXtls]
      exact hmem.tls
    · refine hsm q fun h ↦ ?_
      rcases h with h | h | h | h | h
      · exact hq (.inl h)
      · exact hq (.inr (.inr (.inr h)))
      · exact hq (.inr (.inl h))
      · exact hq (.inr (.inr (.inl h)))
      · exact hit h
  · rcases hfresh q (hos q ho) with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
end

end

#guard_axioms link_next
#guard_axioms run_step
#guard_axioms tail_hyps
#guard_axioms chain_spec
#guard_axioms append_spec
#guard_axioms srow_bytes_model

end ProverX64V3Clmul.Trace.Append
