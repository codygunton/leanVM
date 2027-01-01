module

public import ProverX64V3Clmul.Ntt.Deep.IpSite
public import ProverX64V3Clmul.Ntt.Transform.MdDeep
public import ProverX64V3Clmul.Ntt.Transform.MdRows
public import ProverX64V3Clmul.Ntt.Transform.DiWalk
public import ProverX64V3Clmul.Ntt.Transform.PoGather
public import ProverX64V3Clmul.Ntt.Transform.SkSite
import ProverAsm.Commit.X64.Keep.Hold
import ProverX64V3Clmul.Ntt.Transform.DpRows
import ProverX64V3Clmul.Ntt.Transform.HaStart
import ProverX64V3Clmul.Ntt.Transform.WpRows
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`'s deep pass: the job as the closure's proof names it

- `Call.ipArgs`: the numbers and the addresses of the job, whose words are in `transform`'s frame.
- `Pre.ip_shape`: the job's shape. `Call.ip_words`: the job's words, from `Call.DeepEnv`.
- `Call.ip_blk`: the sink's block of a task is the task's rows after the deep layers.
- `Call.IpByte`: what the site needs of a byte that the claims read. `Call.ip_at`: the site (`IpAt`) of each dispatch of
  the job, on the pool or on one thread.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.Deep (IpArgs IpAt)

set_option Elab.async false

/-- **The deep pass's job**, `ev` and `tb` the table's buffers. -/
@[expose] public def Call.ipArgs (c : Call) (ev tb : BitVec 64) : IpArgs where
  p := c.deepPlan
  lt := c.a.blockLog c.T
  firstRow := c.a.firstRow
  held := c.a.windowRows
  env := c.fr 128
  e := c.fr 176
  clp := c.fr 152
  cl := c.fr 216
  view := c.fr 40
  w := c.a.w
  ntt := reg c.m0 .rsi
  ev := ev
  tb := tb
  a0 := c.fr 208
  a1 := c.fr 328
  a2 := c.fr 568
  a4 := c.fr 544
  a5 := c.fr 552
  a6 := c.fr 560
  a7 := c.fr 192
  a8 := c.fr 296
  a9 := c.fr 200
  s := c.a.sink

/-- **A byte that the deep pass's claims read**, at the entry: in the frame's words of the job, or off the call's stack;
none of the runtime's, the scratches', the pool's or the sink's; and in no GOT slot but those of the closure's calls. -/
public structure Call.IpByte [Kraken.Labels] (c : Call) (q : BitVec 64) : Prop where
  stk : scratchRet c.m0 c.S q → c.fbase.toNat + 40 ≤ q.toNat ∧ q.toNat < c.fbase.toNat + 632
  own : ¬ c.σ.own q
  scr : ¬ InRegions (c.sc.regions c.T) q
  pool : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  some : (c.m0.dmem.get? q).isSome
  job : ¬ JobByte c.J c.H c.m0.dmem q
  fresh : ¬ c.j.Fresh q
  got : GotApart q 1 ∨ ∃ l ∈ ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, InRange (gotAddr l) 8 q

/-- **The regions that the claims read and `transform` never writes**: the sink's `call` slot, the `tls_index` of
`SCRATCH`, the table and the read-only tables. -/
@[expose] public def Call.ipIn [Kraken.Labels] (c : Call) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(c.a.sink.vtable + BitVec.ofNat 64 vtableCall, 8), (addrOf scratchTlsIndexLabel, 16)] ++
    (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables)

public section

section
variable [Kraken.Labels] {StpS : MachineState → Prop} {c : Call} {ev tb : BitVec 64}

/-- The window is one of the job's regions. -/
theorem Call.ip_win : winRegion c.a.w c.a.numNtts c.a.windowRows ∈ (c.ipArgs ev tb).rs := by
  refine List.mem_append_left _ ?_
  iterate 16 refine List.mem_cons_of_mem _ ?_
  exact List.mem_cons_self

/-- A task of the deep pass holds the deep layers. -/
theorem deep_sub (hp : Pre c) (hlt : c.ds < c.a.N) : c.a.N - c.ds ≤ c.a.blockLog c.T := by
  have h0 : 0 < c.ds := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, h1, -⟩ := hp.pre
    have hle : c.a.start ≤ c.ds := by
      unfold Call.ds planDeepStart
      exact Nat.le_max_right _ _
    omega
  unfold TransformArgs.blockLog chosenLog
  dsimp only
  rw [ite_eq_left ⟨h0, hlt⟩]
  exact Nat.le_max_left _ _

/-- **A task's rows take less than `2 ^ 55` lines**: a task of the deep pass has at most `2 ^ 18` rows, of at most 4096
words. -/
theorem ip_need (hp : Pre c) (hlt : c.ds < c.a.N) (hn : c.a.numNtts ≤ 4096) : (c.ipArgs ev tb).need < 2 ^ 55 := by
  have h0 : 0 < c.ds := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, h1, -⟩ := hp.pre
    have hle : c.a.start ≤ c.ds := by
      unfold Call.ds planDeepStart
      exact Nat.le_max_right _ _
    omega
  have a := ProverAsm.Commit.X64.Keep.planFit_lt (w := 2 ^ 18) (rw := c.a.numNtts) (by decide)
  have b := ProverAsm.Commit.X64.Keep.planFit_lt (w := 2 ^ 17) (rw := c.a.numNtts) (by decide)
  have h1 : c.a.N - c.ds ≤ 18 := by
    unfold Call.ds planDeepStart
    dsimp only
    split <;> omega
  have h2 : c.a.blockLog c.T ≤ 18 := by
    unfold TransformArgs.blockLog chosenLog
    dsimp only
    rw [ite_eq_left ⟨h0, hlt⟩]
    exact Nat.max_le.mpr ⟨h1, Nat.le_trans (Nat.min_le_left _ _) (by omega)⟩
  have h3 : c.a.numNtts * 2 ^ c.a.blockLog c.T ≤ 4096 * 2 ^ 18 :=
    Nat.mul_le_mul hn (Nat.pow_le_pow_right (by decide) h2)
  show (c.a.numNtts * 2 ^ c.a.blockLog c.T + 7) / 8 < 2 ^ 55
  omega

/-- **The job's shape.** -/
theorem Pre.ip_shape (hp : Pre c) (hlt : c.ds < c.a.N) : (c.ipArgs ev tb).Shape := by
  have hB := ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre
  have hd : 2 ^ c.a.blockLog c.T ∣ c.a.windowRows := Nat.dvd_of_mod_eq_zero hB.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, hwin, -, -, -, h63, hrows, hmod, hdom, -⟩ := hp.pre
  have hnw : c.a.w.toNat + 8 * (c.a.windowRows * c.a.numNtts) ≤ 2 ^ 64 := hwin.2.2.2.2.2.1
  have hpos : 0 < c.a.windowRows := by
    rcases hrows with h | ⟨h, -⟩ <;> rw [h] <;> exact Nat.two_pow_pos _
  have hle : c.a.numNtts * 2 ^ c.a.blockLog c.T ≤ c.a.windowRows * c.a.numNtts := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos hd)
  exact {
    sub := deep_sub hp hlt
    le := hB.1
    dim := h63
    dimPos := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    deep := Nat.le_of_lt hlt
    first := Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hmod)
    held := hd
    dom := hdom
    pos := hp.num_pos
    fits := by
      show c.a.numNtts * 2 ^ c.a.blockLog c.T ≤ 2 ^ 61
      omega
    len := by
      show c.a.windowRows * c.a.numNtts ≤ 2 ^ 61
      omega }

/-- **The job's words**, from the frame's and from the inputs, which are as at the entry. -/
theorem Call.ip_words {d : DataMem} (h : c.DeepEnv d) (hs : VtableSlotAt d c.a.sink.vtable vtableCall c.a.sink.entry)
    (hw : Mapped d c.a.w (8 * (c.a.windowRows * c.a.numNtts))) (hn : NttAt d (reg c.m0 .rsi) ev tb c.a.N)
    (ht : ∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) : (c.ipArgs ev tb).Words d where
  env := h.env
  caps := h.words
  first := h.first
  defer := h.defer
  task := h.chunk
  logD := h.logD
  ntts := h.num
  deep := h.deepStart
  outer := h.outer
  sink := h.data
  vtable := h.dataVt
  logTask := h.logTask
  slot := hs
  win := hw
  table := hn
  tabs := ht

/-- **The sink's block of a task** is the task's rows after the deep layers, on a window that holds the codeword before
these layers. -/
theorem Call.ip_blk (hp : Pre c) (hlt : c.ds < c.a.N) {d : DataMem} (hr : c.RowsD d) {i : Nat}
    (hi : i < c.a.windowRows / 2 ^ c.a.blockLog c.T) : c.blk (c.a.firstRow + i * 2 ^ c.a.blockLog c.T) =
      deepRows c.deepPlan (c.a.blockLog c.T) ((c.ipArgs ev tb).ft + i) (winBuf d c.a.w c.a.numNtts c.a.firstRow) := by
  have S := hp.ip_shape (ev := ev) (tb := tb) hlt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, hsN, -⟩ := hp.pre
  have hst : c.a.start ≤ c.ds := by
    unfold Call.ds planDeepStart
    exact Nat.le_max_right _ _
  have h1 : 2 ^ c.a.blockLog c.T ∣ c.a.firstRow := S.first
  have h2 : 2 ^ c.a.blockLog c.T ∣ c.a.windowRows := S.held
  have e : c.a.firstRow + i * 2 ^ c.a.blockLog c.T = ((c.ipArgs ev tb).ft + i) * 2 ^ c.a.blockLog c.T := by
    show _ = (c.a.firstRow / 2 ^ c.a.blockLog c.T + i) * 2 ^ c.a.blockLog c.T
    rw [Nat.add_mul, Nat.div_mul_cancel h1]
  have hm : (i + 1) * 2 ^ c.a.blockLog c.T ≤ c.a.windowRows := by
    have := Nat.mul_le_mul_right (2 ^ c.a.blockLog c.T) (Nat.succ_le_of_lt hi)
    rwa [Nat.div_mul_cancel h2] at this
  rw [Nat.add_mul, Nat.one_mul] at hm
  show blockRows c.a.N c.a.start c.a.numNtts (c.a.blockLog c.T) c.a.lane _ = _
  rw [e]
  refine blockRows_deep c.deepPlan (held := c.a.windowRows) (first := c.a.firstRow) hst S.deep S.dim S.sub h1 h2 S.dom
    (by rw [← e]; omega) (by rw [← e]; omega) fun q hq hq' l hl => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact Call.winBuf_of (f := beforeDeepAt c.a.N c.a.start c.ds c.a.lane) (hr r (by omega) l hl)

/-- The job's bytes are in no GOT slot. -/
theorem job_got {exe : Executable} {Ss : Nat} {Bad : BitVec 64 → Prop}
    (hP : TransformPreOnceTo StpS Bad exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0) {q : BitVec 64}
    (hq : c.J q) : GotApart q 1 := by
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  exact (S0.job q (.inl hq)).1.2.1

end

section
variable [Host] {Stp StpS : MachineState → Prop} {c : Call} {it ev tb : BitVec 64} {Loc : Type} {D : Disp}
  {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {Ss k ka kf kr N0 : Nat}

/-- A region of the frame does not wrap around. -/
theorem Pre.fr_nowrap (hp : Pre c) {o n : Nat} (ho : o + n ≤ 632) (hn : 0 < n) : NoWrap (c.fr o) n := by
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  unfold NoWrap
  show (c.fbase + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
  rw [po_add (by omega)]
  omega

/-- **No region of the job wraps around.** -/
theorem Pre.ip_nw (hp : Pre c) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (hw : NoWrap (addrOf scratchTlsIndexLabel) 16) :
    ∀ r ∈ (c.ipArgs ev tb).rs, NoWrap r.1 r.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hsl, -, hR, -⟩ := hp.pre
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
  have reg : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables, NoWrap r.1 r.2 :=
    fun _ hr => (hR.entry hr).1.1
  have hs : NoWrap (c.a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 := by
    have h := hsl.2
    unfold NoWrap vtableCall at *
    rw [po_add (by omega)]
    omega
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [Call.ipArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    any_goals exact hp.fr_nowrap (by simp) (by simp)
    · exact hs
    · exact hw
    · exact reg (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) (by simp [TransformArgs.regions])
  · rcases List.mem_append.mp hr with hr | hr
    · exact reg r (List.mem_append_left _ (by
        simp only [TransformArgs.regions, List.mem_append]
        exact .inr hr))
    · exact reg r (List.mem_append_right _ hr)

/-- **The inputs are as at the entry** in each state that `transform` reaches. -/
theorem Call.LateM.ip_in {σ : RtState} {ls : Nat → BitVec 64 × Nat} {d : DataMem} (L : c.LateM it σ ls d) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hi : c.InlShared it) (hso : c.SinkOff it) (ht : c.ScratchTls it)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) (hb : ∀ q, (c.ipArgs ev tb).R q → c.IpByte q) {q : BitVec 64}
    (hq : InRegions (c.ipIn ev tb) q) : d.get? q = c.m0.dmem.get? q := by
  have hr : (c.ipArgs ev tb).R q := by
    obtain ⟨r, hr, hx⟩ := hq
    refine .inl ⟨r, ?_, hx⟩
    rcases List.mem_append.mp hr with hr | hr
    · refine List.mem_append_left _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [Call.ipArgs]
    · exact List.mem_append_right _ hr
  obtain ⟨-, b2, b3, b4, b5, -, -, -⟩ := hb q hr
  -- off the stack, the window, the source and `IN_TASK`
  have key : ¬ scratchRet c.m0 c.S q ∧ ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∧
      ¬ InRange (reg c.m0 .r8) 32 q ∧ q ≠ it := by
    obtain ⟨r, hr, hx⟩ := hq
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨s1, s2⟩ := hP.2.2.2.2.2.2.1.slotArgs q hx
        exact ⟨(hP.2.2.2.2.2.2.1.slot q hx).1, s1, s2, hso.slotIt q hx⟩
      · exact ⟨ht.stack q hx, ht.window q hx, ht.src q hx, ht.inTask q hx⟩
    · obtain ⟨ev', tb', hN', -, -, hI⟩ := hp.inputs hi
      obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
      obtain ⟨a1, -, -, -, a5, a6, -⟩ := hI q ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hx⟩
      refine ⟨a1, fun hw => ?_, a5, a6⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, -, -, -, -, hR, -⟩ := hp.pre
      obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
      have hl : c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables =
          [(reg c.m0 .rdi, 48), (c.a.win, windowBytes), (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), (c.a.src, 32),
            (c.a.msgPtr, 8 * c.a.msg.length)] ++ (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++
              tableRegions transformTables) := by
        simp only [TransformArgs.regions, List.append_assoc]
      have hap := (window_split hR).2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
      have nw : ∀ r' ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables,
          NoWrap r'.1 r'.2 := fun _ h => (hR.entry h).1.1
      rw [hl] at nw
      exact Fragment.not_apart (nw (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) (by simp))
        (nw r (List.mem_append_right _ hr)) hw hx hap
  refine L.core.mem q (hp.far_lateS key.1 (not_gone b2 b5 b3) b3 key.2.1 key.2.2.1 key.2.2.2 fun hT =>
    hp.quiet_late hT (fun h => b4 (.inl (.inl h))) fun h => b4 (.inr ?_))
  rcases h with h | ⟨i, -, hi, h⟩
  · exact .inr ⟨hT, h⟩
  · exact .inl ⟨i, hi, .inr h⟩

/-- **The deep pass's site**, for each dispatch `D` of its job and each form `P` of the sink's code:

- `hb`, `hd`: the bytes that the claims read, at `transform`'s entry and for the dispatch;
- `hg`: the job's regions hold no byte of a GOT slot (`Call.ip_rsGot`);
- `hin`, `he`, `hr`, `hH`: the dispatch's memory has the inputs and the job's heap of the entry, the job's words in the
  frame, and the window's rows before the deep layers. -/
theorem Call.ip_at (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hlt : c.ds < c.a.N) (hw0 : c.a.w ≠ 0) (ht : c.ScratchTls it)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code k)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hL : ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0) (E : LocalJob.EntryOk D) (B : BarFix D)
    (hnl : c.a.numNtts ≤ 4096)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st)
    (hrt : D.rt = c.rt) (hT : D.T ≤ c.T) (htb : D.tbs = c.sc.tbs)
    (hof : D.off = c.sc.off) (hj1 : D.job.entry = vtEntry deepInPlaceVtableLabel)
    (hj2 : D.job.data = c.fr 128) (hj3 : D.job.tasks = c.a.windowRows / 2 ^ c.a.blockLog c.T)
    (hPS : P.S = Ss) (hPs : P.sink = c.a.sink) (hPj : P.j = c.j)
    (hPJ : P.J = c.J) (hPH : P.H = c.H) (hPf : P.first = c.a.firstRow) (hPk : P.k = c.a.blockLog c.T)
    (hPb : P.blk = c.blk) (h1 : Ss + 160 ≤ D.S) (h2 : c.rt.budget + 288 ≤ D.S) (h3 : c.rt.budget + N0 + 208 ≤ D.S)
    (hroom : ∀ w < D.T, D.S ≤ (D.stk w).toNat ∧ (D.stk w).toNat + 8 ≤ 2 ^ 64) (hbad : ∀ q, D.Stacks q → ¬ Bad q)
    (hb : ∀ q, (c.ipArgs ev tb).R q → c.IpByte q) (hg : ∀ q, InRegions (c.ipArgs ev tb).rs q → GotApart q 1)
    (hd : ∀ q, (c.ipArgs ev tb).R q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q)
    (hin : ∀ q, InRegions (c.ipIn ev tb) q → D.mem.get? q = c.m0.dmem.get? q) (he : c.DeepEnv D.mem)
    (hr : c.RowsD D.mem) (hH : c.H D.mem = c.H c.m0.dmem) : IpAt D (c.ipArgs ev tb) k ka kf kr N0 P Bad := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hnw := hp.ip_nw hN ht.index.2.1
  obtain ⟨-, -, -, -, -, -, -, -, htab, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd0, -, -,
    hsl, -⟩ := hp.pre
  have inp : ∀ r ∈ c.ipIn ev tb, ∀ i < r.2, D.mem.get? (r.1 + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi => hin _ ⟨r, hr, ProverAsm.Runtime.inRange_ofLt hi⟩
  have words : (c.ipArgs ev tb).Words D.mem := by
    refine Call.ip_words he ⟨hsl.1.of_agree (inp (_, 8) List.mem_cons_self), hsl.2⟩ (fun i hi => ?_) ?_ fun t ht' => ?_
    · exact (hd _ (.inl ⟨_, Call.ip_win, ProverAsm.Runtime.inRange_ofLt hi⟩)).2.1
    · refine ProverAsm.Commit.X64.Keep.nttAt_agree hN (hnw (reg c.m0 .rsi, nttBytes) (List.mem_append_right _
        (List.mem_append_left _ List.mem_cons_self))) fun a ⟨r, hr, ha⟩ => hin a
          ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), ha⟩
    · intro i hi
      refine Eq.trans ?_ ((htab t ht').1.1 i hi)
      exact inp (addrOf t.1, t.2.length) (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨t, ht', rfl⟩))) i hi
  exact
    { entryOk := E
      bar := B
      small := ip_need hp hlt hnl
      null := hnull
      code := hk
      reserve := hka
      grow := hkf
      register := hkr
      layers := hL
      entry := hj1.trans (deep_entry hk)
      data := hj2
      tasks := hj3
      sink := hPs
      dataNe := hd0
      winNe := hw0
      roomSink := by rw [hPS]; exact h1
      roomRt := by rw [hrt]; exact h2
      roomLay := by rw [hrt]; exact h3
      shape := hp.ip_shape hlt
      nw := hnw
      aligned := fun t ht' => (htab t ht').1.2
      words := words
      rs := fun q hq => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hd q hq
        exact ⟨a1, a2, a3, a4, a5, by rw [hPJ]; exact fun h => (hb q hq).job (.inl h)⟩
      heap := fun b hb' q hin' hq => by
        rw [hPH, hH] at hb'
        exact (hb q hq).job (.inr ⟨b, hb', hin'⟩)
      fresh := fun q hq => by
        rw [hPj]
        exact (hb q hq).fresh
      cellFresh := fun w hw q hq => by
        rw [hPj]
        rw [htb, hof] at hq
        exact hP.2.2.2.2.2.2.1.cells w (Nat.lt_of_lt_of_le hw hT) q hq
      cells := fun w hw => by
        rw [htb, hof]
        exact hPR.2.1 w (Nat.lt_of_lt_of_le hw hT)
      tls := ⟨fun i hi => by
          rw [inp (_, 16) (List.mem_cons_of_mem _ List.mem_cons_self) i hi]
          exact ht.index.1 i hi, ht.index.2.1, ht.index.2.2.of_agree fun i hi => by
          have h := inp (addrOf scratchTlsIndexLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self) (8 + i) (by
            show 8 + i < 16
            omega)
          rwa [← po_off] at h⟩
      dtp := by
        rw [hof]
        exact ht.dtp
      cxa := ht.cxa
      first := hPf
      logRows := hPk
      blk := fun i hi => by
        rw [hj3] at hi
        rw [hPb, hPf, hPk]
        exact Call.ip_blk hp hlt hr hi
      room := hroom
      bad := hbad
      got := fun q hq => by
        rw [hPJ] at hq
        exact job_got hP hq
      rsGot := hg }

end

end

#guard_axioms Pre.ip_shape
#guard_axioms Call.ip_words
#guard_axioms Call.ip_blk
#guard_axioms Call.LateM.ip_in
#guard_axioms Call.ip_at

end ProverX64V3Clmul.Ntt.Transform
