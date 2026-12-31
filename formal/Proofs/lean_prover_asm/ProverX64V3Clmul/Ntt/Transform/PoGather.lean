module

public import ProverX64V3Clmul.Ntt.GatheredRun.Seg1
public import ProverX64V3Clmul.Ntt.Transform.PoInline
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch: the job is a site of `GatheredPass::run`

`Call.gjob` is the pass's job as `GatheredRun.GJob`. `DrainEntry.gsite` proves `GatheredRun.Site` of it at `drain`'s
entry on the pool's path: the environment, the tables and the message in place, and each byte that a claim uses off
what the pool, the runtime and the other workers use.

**The premise** `Call.ScratchTls` is what the closure's calls of `__tls_get_addr` and `register` need, and what
`TransformPre` does not say. Most of its fields are on the `tls_index` of `SCRATCH`: it is in memory with offset `0`,
and apart from all that is written. The rest: `SCRATCH`'s offset, that `__cxa_thread_atexit_impl` is linked, and that
the window is apart from the `call` slot of the job's vtable. `Call.Entry.of_pre` (`WholePre.lean`) gives it from
`TransformPreOnce`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The first gathered pass's job**, its table's buffers at `ev` and `tb`. -/
def Call.gjob (c : Call) (ev tb : BitVec 64) (stream : Bool) : GJob where
  gp := c.passGp
  msg := c.a.msg.toArray
  msgPtr := c.a.msgPtr
  len := c.a.msg.length
  nLanes := c.a.nLanes
  stream := stream
  env := c.fr 216
  pass := c.fr 328
  win := c.a.win
  ntt := reg c.m0 .rsi
  basep := c.fr 88
  w := c.a.w
  ev := ev
  tb := tb

/-- The dispatch in the machine's terms, from `drain`'s entry `m`: a claim's stack of `S` bytes, the claims' stacks at
`stk` in the memory `mem`. -/
abbrev Call.gdisp (c : Call) (S : Nat) (σ : RtState) (m : MachineData) (slot : BitVec 64 → Prop)
    (stop : MachineState → Prop) (stk : Nat → BitVec 64) (mem : DataMem) : Disp :=
  dispOf c.rt S c.T c.sc.tbs c.sc.off c.passJob c.cell σ c.sc.lines 0 m slot (fun _ => False) stop stk mem

/-- A byte of `SCRATCH`'s `tls_index`. -/
abbrev TlsByte (q : BitVec 64) : Prop := InRange (addrOf scratchTlsIndexLabel) 16 q

/-- **What the job needs beyond `TransformPre`** (the module's docstring); `it` is `IN_TASK`'s byte. -/
structure Call.ScratchTls (c : Call) (it : BitVec 64) : Prop where
  index : TlsIndexAt c.m0.dmem (addrOf scratchTlsIndexLabel)
  own : ∀ q, TlsByte q → ¬ c.σ.own q
  stack : ∀ q, TlsByte q → ¬ scratchRet c.m0 c.S q
  got : ∀ q, TlsByte q → GotApart q 1
  scr : ∀ q, TlsByte q → ¬ InRegions (c.sc.regions c.T) q
  src : ∀ q, TlsByte q → ¬ InRange (reg c.m0 .r8) 32 q
  inTask : ∀ q, TlsByte q → q ≠ it
  pool : ∀ q, TlsByte q → ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  window : ∀ q, TlsByte q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q
  windowVt : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
    ¬ InRange (addrOf gatheredRunVtableLabel + BitVec.ofNat 64 vtableCall) 8 q
  dtp : ScratchDtpoff c.sc.off
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0

/-- **A byte that the job may use** at `drain`'s entry `m`, a claim's stack of `S` bytes, the lines `ls`: as at the
site's start (`d0`), data memory, off `drain`'s stack, the runtime's memory, the scratches and the pool's bytes. -/
structure Call.Free (c : Call) (S : Nat) (ls : Nat → BitVec 64 × Nat) (σ : RtState) (d0 : DataMem) (m : MachineData)
    (q : BitVec 64) : Prop where
  same : m.dmem.get? q = d0.get? q
  mapped : (m.dmem.get? q).isSome
  stack : ¬ scratch m (S + drainFrame) q
  off : OffRt σ c.T c.sc.tbs c.sc.off ls q
  pool : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q

end

end

public section

/-- The table's header determines its buffers. -/
theorem ntt_unique {d : DataMem} {a ev tb ev' tb' : BitVec 64} {N : Nat} (h : NttAt d a ev tb N)
    (h' : NttAt d a ev' tb' N) : ev = ev' ∧ tb = tb' := by
  have addr : ∀ {p x z : BitVec 64}, UsizeAt d p x.toNat → UsizeAt d p z.toNat → x = z := fun hx hz => by
    have e := (ProverAsm.Bus.X64.word_of_usizeAt hx).symm.trans (ProverAsm.Bus.X64.word_of_usizeAt hz)
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using e
  obtain ⟨⟨⟨_, -, h1, -⟩, -⟩, ⟨_, -, h2, -⟩, -⟩ := h
  obtain ⟨⟨⟨_, -, h1', -⟩, -⟩, ⟨_, -, h2', -⟩, -⟩ := h'
  exact ⟨addr h1 h1', addr h2 h2'⟩

section
variable [Host] {k : Nat} {c : Call} {Sc S : Nat} {it ev tb : BitVec 64} {σ : RtState} {stream : Bool}

/-! ## The job's bytes at the entry -/

/-- **A byte of the inputs is none of the pool's**, and a byte of the window is none of the words that a worker's start only reads. -/
theorem Pre.input_pool (hp : Pre c) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {q : BitVec 64}
    (hq : InRegions (c.inRs ev tb) q) :
    ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∧
      (2 ≤ c.T → InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ ThreadRo q) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev', tb', hntt, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -, -, -, hSA, -⟩ := hp.pre
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hntt
  obtain ⟨-, -, -, hsh, hro, -⟩ := hSA
  obtain ⟨r, hr, hin⟩ := hq
  have hrs : r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables := by
    have hl : c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables =
        [(reg c.m0 .rdi, 48), (c.a.win, windowBytes), (c.a.w, 8 * (c.a.windowRows * c.a.numNtts))] ++
          ((c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) :: (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++
            tableRegions transformTables))) := by
      simp only [TransformArgs.regions, List.cons_append, List.nil_append]
    rw [hl]
    exact (List.mem_append.mp hr).elim (fun h => List.mem_append_left _ (List.mem_cons_of_mem _ h))
      fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have hw : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by simp [TransformArgs.regions]
  exact ⟨fun h => (hsh q h).2.2.2 ⟨r, List.mem_append_right _ hrs, hin⟩,
    fun hT hx h => hR.not_ro hw hx ((hro hT q h).2.2.2.2 _ (List.mem_append_left _ hw) hx)⟩

/-- **The window's words are apart from the other inputs.** -/
theorem Pre.window_apart (hp : Pre c) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) {r : BitVec 64 × Nat}
    (hr : r = (c.a.win, windowBytes) ∨ r ∈ (c.a.msgPtr, 8 * c.a.msg.length) ::
      (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables)) : ¬ InRange r.1 r.2 q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev', tb', hntt, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := hp.pre
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hntt
  have hl : c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables =
      (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) :: (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ::
        (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) :: (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++
          tableRegions transformTables)) := by
    simp only [TransformArgs.regions, List.cons_append, List.nil_append]
  have nw : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables, NoWrap r.1 r.2 :=
    fun _ h => (hR.entry h).1.1
  rw [hl] at nw
  obtain ⟨pb, p2⟩ := window_split hR
  have mw : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) ::
      (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) :: (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) ::
        (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables)) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  intro hin
  rcases hr with rfl | hr
  · exact Fragment.not_apart (nw _ (List.mem_cons_of_mem _ List.mem_cons_self)) (nw _ mw) hin hq
      (pb (c.a.win, windowBytes) (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact Fragment.not_apart (nw _ mw) (nw r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))) hq hin (p2 r (List.mem_cons_of_mem _ hr))

/-! ## The job's bytes at `drain`'s entry -/

/-- A shared byte of the job is one of the frame, one of the inputs or one of the `tls_index`. -/
theorem greads_cases (hp : Pre c) {q : BitVec 64} (hq : InRegions (c.gjob ev tb stream).reads q) :
    (InRange c.fbase 632 q ∧ c.fbase.toNat + 88 ≤ q.toNat) ∨ InRegions (c.inRs ev tb) q ∨ TlsByte q := by
  obtain ⟨r, hr, hq⟩ := hq
  have rest : ∀ {x : BitVec 64 × Nat}, x ∈ (c.a.msgPtr, 8 * c.a.msg.length) ::
      (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables) → x ∈ c.inRs ev tb := fun h =>
    List.mem_append_right _ h
  rcases List.mem_append.mp hr with hr | hr
  · simp only [Call.gjob, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (fr_slot hp.fr_nw ⟨by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inl (fr_slot hp.fr_nw ⟨by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inr (.inl ⟨_, List.mem_append_left _ List.mem_cons_self, hq⟩)
    · exact .inl (fr_slot hp.fr_nw ⟨by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hq)
    · exact .inr (.inl ⟨_, rest List.mem_cons_self, hq⟩)
    · exact .inr (.inr hq)
  · exact .inr (.inl ⟨r, rest (List.mem_cons_of_mem _ hr), hq⟩)

section
variable {X : PubSite} {ls : Nat → BitVec 64 × Nat} {m0 m : MachineData} {o : MachineState}

/-- A byte off the call's stack, with the entry's facts, is free. -/
theorem DrainEntry.free_of (E : DrainEntry X c it k S ls σ m0.dmem o m)
    (h : PoolSite X c it ls σ m0) (hX : X.Ok)
    (hp : Pre c) (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S) {q : BitVec 64}
    (h1 : ¬ scratchRet c.m0 c.S q) (h2 : ¬ c.σ.own q) (h3 : GotApart q 1) (h4 : ¬ InRegions (c.sc.regions c.T) q)
    (h5 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) (h6 : (c.m0.dmem.get? q).isSome) :
    c.Free S ls σ m0.dmem m q := by
  have F := since_facts h.two (hp.entryOk h.two hs) (E.mem.since h hX hp hs) fun b hb h1 _ => h.live b hb h1
  obtain ⟨f1, f2, f3⟩ := F.off q h1 h2 h6 (by rwa [List.append_nil])
  exact ⟨E.mem.far hX hp h1 fun hin => h5 (.inl (.inl ⟨h.two, .inl hin⟩)), f3,
    fun hx => h1 (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1, ⟨f1, h3, f2⟩, h5⟩

/-- **A byte of the frame**, above `drain`'s return address and off the site's words, is free. -/
theorem DrainEntry.free_frame (E : DrainEntry X c it k S ls σ m0.dmem o m)
    (h : PoolSite X c it ls σ m0) (hp : Pre c)
    (hs : c.PubShared it) (hS : S + drainFrame + 624 ≤ c.S) {q : BitVec 64} (hq : InRange c.fbase 632 q)
    (h8 : c.fbase.toNat + 8 ≤ q.toNat) (hw : ¬ X.InWr c.fbase q) : c.Free S ls σ m0.dmem m q := by
  have hst := hp.fr_stk hq
  obtain ⟨o1, -, o3, o4, o5⟩ := h.stack_off hp hs hst
  refine ⟨E.mem.same q fun hx => hx.elim hw fun hx => o1 ⟨h.two, .inl hx⟩, E.mem.kept q (h.stk q hst), fun hx => ?_,
    ⟨o4, o3, o5⟩, fun hx => ((hp.entryOk h.two hs).shared.2.2.2.1 q hx).1 hst⟩
  have := (hp.callee_stk hS E.rsp (BarFix.toRet hx)).2
  omega

/-- **Each byte that a claim uses, but the GOT slots, is free.** -/
theorem DrainEntry.free (E : DrainEntry passSite c it k S c.sc.lines σ m0.dmem o m)
    (h : PoolSite passSite c it c.sc.lines σ m0) (hp : Pre c)
    (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it) (hS : S + drainFrame + 624 ≤ c.S)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {q : BitVec 64}
    (hq : InRegions (c.gjob ev tb stream).reads q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    c.Free S c.sc.lines σ m0.dmem m q := by
  have inp : InRegions (c.inRs ev tb) q → c.Free S c.sc.lines σ m0.dmem m q := fun hq => by
    obtain ⟨ev', tb', hN', -, -, hI⟩ := hp.inputs hin
    obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hI q hq
    exact E.free_of h passSite_ok hp hs hS h1 h2 h3 h4 (hp.input_pool hN hq).1 h7
  rcases hq with hq | hq
  · rcases greads_cases hp hq with ⟨hq, h88⟩ | hq | hq
    · exact E.free_frame h hp hs hS hq (by omega) (pass_inWr hp.fr_nw h88)
    · exact inp hq
    · exact E.free_of h passSite_ok hp hs hS (ht.stack q hq) (ht.own q hq) (ht.got q hq) (ht.scr q hq) (ht.pool q hq)
        (BarFix.mapped ht.index.1 hq)
  · exact inp ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩

/-- The window is apart from what the claims read. -/
theorem Call.gwindow (hp : Pre c) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N) {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) : ¬ (c.gjob ev tb stream).R q := by
  obtain ⟨ev', tb', hN', -, -, hI⟩ := hp.inputs hin
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
  obtain ⟨h1, -, h3, -⟩ := hI q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  rintro (⟨r, hr, hx⟩ | ⟨l, hl, hx⟩)
  · rcases List.mem_append.mp hr with hr' | hr'
    · simp only [Call.gjob, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1 (hp.fr_stk (fr_slot hp.fr_nw
          ⟨by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hx).1)
      · exact h1 (hp.fr_stk (fr_slot hp.fr_nw
          ⟨by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hx).1)
      · exact hp.window_apart hN hq (.inl rfl) hx
      · exact h1 (hp.fr_stk (fr_slot hp.fr_nw
          ⟨by decide, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩ hx).1)
      · exact hp.window_apart hN hq (.inr List.mem_cons_self) hx
      · exact ht.window q hx hq
    · exact hp.window_apart hN hq (.inr (List.mem_cons_of_mem _ hr')) hx
  · refine h3 l ?_ (q - gotAddr l).toNat hx ?_
    · simp only [GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
    · rw [BarFix.at_off]
      exact BarFix.self q

/-! ## The environment at `drain`'s entry -/

/-- **The job's invariant at 619**, on the pool's path; a window that streams is on 64-byte lines; and the `tls_index`
is as at the entry. -/
theorem Call.PoolAt.inv (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hin : c.InlShared it) (ht : c.ScratchTls it) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    ∃ ev tb stream, NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N ∧ c.runInv ev tb stream s.data.dmem ∧
      (stream = true → c.a.w.toNat % 64 = 0) ∧ ∀ q, TlsByte q → s.data.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨stream, hal, henv⟩ := Call.GaN.genv hp hit harg hSc (B := c619) rfl
    (fun w hw => List.mem_append_right _ (List.mem_append_left _ hw)) hA hA.p.1
  obtain ⟨ev, tb, hntt, htab, hks, hI⟩ := hp.inputs hin
  have hD : c.DAt Sc it g s.data := hA.p.1.1
  refine ⟨ev, tb, stream, hntt, hD.runInv hp hit harg hSc (fun p h1 h2 => hA.kept.getRt h1 h2) henv (fun _ _ => rfl)
    hntt htab hks fun q hq => ?_, hal, fun q hq => hD.memAt.far_same hp hSc (ht.stack q hq) (ht.own q hq) (ht.src q hq)
      (ht.inTask q hq) (BarFix.mapped ht.index.1 hq)⟩
  obtain ⟨h1, h2, -, -, h5, h6, h7⟩ := hI q hq
  exact hD.memAt.far_same hp hSc h1 h2 h5 h6 h7

/-- **A byte of a GOT slot that a claim calls through** is what a claim may read: off what the claims write, data
memory, none of the runtime's, and in no scratch. -/
theorem got_byte {D : Disp} (EA : EntryAt D) (hB : BarFix D)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (hG : GotSlots D.σ D.m.dmem) {l : Label}
    (hl : l ∈ GJob.gotSyms) {q : BitVec 64} (hq : InRange (gotAddr l) 8 q) :
    ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := by
  have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
    simp only [GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
  have hng : ¬ GotApart q 1 := fun ha => ha l hsym.1 (q - gotAddr l).toNat hq (by
    rw [BarFix.at_off]
    exact BarFix.self q)
  obtain ⟨-, h2, h3⟩ := EA.fix q (.inr (.inr (.inr (.inr (.inr (.inl hng))))))
  exact ⟨fun hx => hng ((EA.ok P).loc q hx).1.2.1, P.mapped (BarFix.mapped (hG.1 l hsym.1).1.1 hq),
    fun hr => h2 (P.rtMem hr), hB.got l hsym.1 hsym.2 q hq, h3⟩

/-- **The job is a site of `GatheredPass::run`** at `drain`'s entry, for a claim's stack of `S` bytes and each legal
place of the claims' stacks. -/
theorem DrainEntry.gsite (E : DrainEntry passSite c it k S c.sc.lines σ m0.dmem o m)
    (h : PoolSite passSite c it c.sc.lines σ m0) (hp : Pre c)
    (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (htl : ∀ q, TlsByte q → m0.dmem.get? q = c.m0.dmem.get? q) (hS : S + drainFrame + 624 ≤ c.S)
    (hroom : c.rt.budget + 568 ≤ S) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (hI : c.runInv ev tb stream m0.dmem) {slot : BitVec 64 → Prop} (hslot : ∀ q, ¬ slot q)
    {stop : MachineState → Prop} {D : Disp} {stk : Nat → BitVec 64} {mem : DataMem}
    (hD : D = c.gdisp S σ m slot stop stk mem) (EA : EntryAt D) (hB : BarFix D)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) : Site D (c.gjob ev tb stream) := by
  have hF : ∀ q, InRegions (c.gjob ev tb stream).reads q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      c.Free S c.sc.lines σ m0.dmem m q := fun q hq => E.free h hp hs hin ht hS hN hq
  have EO := hp.entryOk h.two hs
  have L := E.mem.since h passSite_ok hp hs
  -- the bytes but the GOT slots, as `JobOk`
  have hJ : JobOk D (fun q => InRegions (c.gjob ev tb stream).reads q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) (fun _ _ => False) (fun _ _ => False) := by
    subst hD
    refine ⟨fun q hq => (hF q hq).mapped, fun q hq => ?_, fun _ _ _ hq => hq.elim, fun _ _ _ hq => hq.elim⟩
    have f := hF q hq
    obtain ⟨hbar, hid⟩ := free_byte (job := c.passJob) (S' := S) (c0 := 0) (stk := stk) (mem := mem) (slot := slot)
      (priv := fun _ => False) (stop := stop) (md := m) h.two EO L E.rdi f.pool f.off.2.1 id
    exact ⟨f.stack, hid, hbar, f.off⟩
  have use : ∀ q, InRegions (c.gjob ev tb stream).reads q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      D.mem.get? q = m0.dmem.get? q := fun q hq => by
    refine (hJ.job EA P hq).2.1.trans ?_
    rw [hD]
    exact (hF q hq).same
  have hB2 : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hnw : ∀ {o n : Nat}, o + n ≤ 632 → 0 < n → NoWrap (c.fr o) n := fun {o n} hon hn => by
    unfold NoWrap
    show (c.fbase + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    rw [po_add (by omega)]
    omega
  have hinv : (c.gjob ev tb stream).Inv m0.dmem := ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2⟩
  have hcxa := ht.cxa
  refine ⟨EA.ok P, by rw [hD]; exact runEntry_eq, by rw [hD]; rfl,
    hinv.agree (fun q hq => use q (.inl hq)) fun i hi => ?_,
    hnw (o := 216) (n := 32) (by decide) (by decide), hnw (o := 328) (n := 193) (by decide) (by decide),
    fun q hq => ?_, ⟨fun i hi => ?_, ht.index.2.1, ht.index.2.2.of_agree fun i hi => ?_⟩, by rw [hD]; exact ht.dtp,
    hp.passGp_ok, ?_, fun q hq => ⟨Call.gwindow hp hin ht hN hq, ?_⟩, hcxa, by rw [hD]; exact hroom⟩
  · exact (hJ.job EA P (.inr (ProverAsm.Runtime.inRange_ofLt hi))).2.2.1
  · -- the bytes that the claims use
    have reg : InRegions (c.gjob ev tb stream).reads q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
        ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
          ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := fun hq =>
      have hj := hJ.job EA P hq
      have ho := hJ.off q hq
      ⟨hj.1, hj.2.2.1, hj.2.2.2, ho.2.2.1, fun w hw hx => ho.2.2.2.2.2 w hw (.inl hx)⟩
    rcases hq with (hq | ⟨l, hl, hq⟩) | hq
    · exact reg (.inl hq)
    · -- a GOT slot
      exact got_byte EA hB P (by rw [hD]; exact E.rtAt.2.2) hl hq
    · exact reg (.inr hq)
  · have hb : TlsByte (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_ofLt hi
    have hr : InRegions (c.gjob ev tb stream).reads (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) :=
      ⟨(addrOf scratchTlsIndexLabel, 16), by simp [GJob.reads], hb⟩
    rw [use _ (.inl hr), htl _ hb]
    exact ht.index.1 i hi
  · have hb : TlsByte (addrOf scratchTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) :=
      LocalJob.inRange_add (k := 8) (n := 16) (by omega) (show 16 ≤ 2 ^ 32 by decide)
    exact (use _ (.inl ⟨(addrOf scratchTlsIndexLabel, 16), by simp [GJob.reads], hb⟩)).trans (htl _ hb)
  · exact Nat.le_trans (Nat.le_add_left _ _) (hI.1.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · -- no claim writes a byte that the pool's code reads
    have f := hF q (.inr hq)
    have hq' : InRegions (c.inRs ev tb) q := ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
    subst hD
    refine free_write (rt := c.rt) (S' := S) (σ0 := c.σ) (σ := σ) (sc := c.sc) (md := m) (m := c.m0) (job := c.passJob)
      (lines := c.sc.lines) (c0 := 0) (stk := stk) (mem := mem) (priv := fun _ => False) (stop := stop) f.pool f.off.2.1
      (ht.windowVt q hq) (fun hr => ?_) (hslot q) ((hp.input_pool hN hq').2 h.two hq)
    obtain ⟨ev', tb', hN', -, -, hI'⟩ := hp.inputs hin
    obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
    rw [show rspOf m = c.fbase from E.rsp] at hr
    exact (hI' q hq').1 (hp.fr_stk (Nat.lt_of_lt_of_le hr (by decide)))

end

end

end

#guard_axioms Call.PoolAt.inv
#guard_axioms got_byte
#guard_axioms DrainEntry.gsite

end ProverX64V3Clmul.Ntt.Transform
