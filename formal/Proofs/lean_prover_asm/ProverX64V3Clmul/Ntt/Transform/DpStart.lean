module

public import ProverX64V3Clmul.Ntt.Transform.DpJoin
public import ProverX64V3Clmul.Ntt.Transform.HaStart
public import ProverX64V3Clmul.Ntt.Transform.MdDeep
import ProverX64V3Clmul.Runtime.ReservePcsSeg
import ProverAsm.Heavy

/-!
# `transform`'s deep pass: from directive 1021 to its dispatch

- `Call.DeepEnv.keep`: the job stays in the frame.
- `Call.midWords`: a cut from 820 on knows the frame's words for the return, and `IN_TASK` is `0`. `Call.AtM.overAt`:
  with no deep pass, directive 1160 is `hand_over`'s start.
- `Call.DeepSet`: the setup is over: the job in the frame, the window's rows before the deep layers, the record
  `Call.LateM`, `IN_TASK` set and its address in RBX.
- `Call.AtM.deepSet`: the run to it, at 1036 with two tasks and two threads or more, else at the inline call (1149).
  No stop is on the way.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- **The deep pass's setup is over**, the runtime at `σ`, the workers' lines `ls`: the task count in R14, the defer
flag `1` in RBP, `IN_TASK`'s address in RBX. -/
structure Call.DeepSet [Kraken.Labels] (c : Call) (it : BitVec 64) (ls : Nat → BitVec 64 × Nat) (σ : RtState)
    (m : MachineData) : Prop where
  rsp : rspOf m = c.fbase + 8#64
  df : m.df = false
  tasks : (reg m .r14).toNat = c.a.windowRows / 2 ^ c.a.blockLog c.T
  flag : (reg m .rbp).toNat % 256 = 1
  itr : reg m .rbx = it
  set : m.dmem.get? it = some 1
  late : c.LateM it σ ls m.dmem
  env : c.DeepEnv m.dmem
  lt : c.ds < c.a.N
  rows : c.RowsD m.dmem
  words : c.EndWords true m.dmem
  job : ∀ q, JobByte c.J c.H c.m0.dmem q → m.dmem.get? q = c.m0.dmem.get? q

end

public section

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64} {Bad : BitVec 64 → Prop} {Sc Ss : Nat}

omit [Host] in
/-- **The job stays in the frame** in memory that keeps the frame from offset `40` on, but the four bytes at
`104`, where the site keeps the lock's flag. -/
theorem Call.DeepEnv.keep [Kraken.Labels] {d d' : DataMem} (h : c.DeepEnv d)
    (hd : ∀ i, 40 ≤ i → i < 632 → (i < 104 ∨ 108 ≤ i) → d'.get? (c.fr i) = d.get? (c.fr i)) : c.DeepEnv d' := by
  have ub : ∀ {a b v : Nat}, 40 ≤ a + b ∧ a + b + 8 ≤ 632 ∧ (a + b + 8 ≤ 104 ∨ 108 ≤ a + b) →
      UsizeAt d (off (c.fr a) b) v → UsizeAt d' (off (c.fr a) b) v := fun {a b v} hab hw => ⟨hw.1, fun i hi => by
    have hi8 : i < 8 := hi
    have h := hw.2 i hi
    change d.get? (off (off (c.fr a) b) i) = _ at h
    show d'.get? (off (off (c.fr a) b) i) = _
    rw [c.fr_off, c.fr_off] at h ⊢
    exact (hd _ (by omega) (by omega) (by omega)).trans h⟩
  have u : ∀ {a v : Nat}, 40 ≤ a ∧ a + 8 ≤ 632 ∧ (a + 8 ≤ 104 ∨ 108 ≤ a) → UsizeAt d (c.fr a) v →
      UsizeAt d' (c.fr a) v := fun {a v} ha hw => by
    have h := ub (a := a) (b := 0) ha (v := v)
    rw [show off (c.fr a) 0 = c.fr a from BitVec.add_zero _] at h
    exact h hw
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h.env
  refine ⟨⟨u (by decide) e1, u (by decide) e2, ub (by decide) e3, u (by decide) e4, u (by decide) e5, ub (by decide) e6,
    ub (by decide) e7⟩, fun w hw => ub ?_ (h.words w hw), u (by decide) h.first, fun w hw => ub ?_ (h.plan w hw),
    fun i hi => ?_, u (by decide) h.chunk, u (by decide) h.logD, u (by decide) h.num, u (by decide) h.deepStart,
    u (by decide) h.outer, u (by decide) h.data, u (by decide) h.logTask, ub (by decide) h.planVt,
    ub (by decide) h.dataVt⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
  · have hi1 : i < 1 := hi
    have hb := h.defer i hi
    change d.get? (off (off (c.fr 328) 80) i) = _ at hb
    show d'.get? (off (off (c.fr 328) 80) i) = _
    rw [c.fr_off, c.fr_off] at hb ⊢
    exact (hd _ (by omega) (by omega) (by omega)).trans hb

/-- **What a cut from 820 on knows** for the return: the return address, the saved registers, the result's address, the
plan's words; and `IN_TASK` is `0`. -/
theorem Call.midWords {B : Cut2} (hBr : B.rs = gaRs) (hBw : ∀ w ∈ mdW, w ∈ B.words)
    {P : (Nat → BitVec 64) → MachineData → Prop} {rel : Option (BitVec 64 → Prop)} {g : Nat → BitVec 64}
    {s : MachineState} (hp : Pre c) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s rel)
    (hT : c.MidAt it g s.data) :
    (∀ q, InRange (rspOf c.m0) 8 q → s.data.dmem.get? q = c.m0.dmem.get? q) ∧
      (∀ y ∈ [(Reg64.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)],
        WordAt s.data.dmem (c.fr y.2) 8 (reg c.m0 y.1).toNat) ∧
      WordAt s.data.dmem (c.fr 528) 8 (reg c.m0 .rdi).toNat ∧
      (∀ y ∈ [(32, c.a.N), (72, c.a.numNtts), (136, c.a.start), (64, c.ds), (168, planFit (2 ^ 17) c.a.numNtts)],
        WordAt s.data.dmem (c.fr y.1) 8 y.2) ∧ s.data.dmem.get? it = some 0 ∧
      WordAt s.data.dmem (c.fr 24) 8 c.a.win.toNat ∧ WordAt s.data.dmem (c.fr 312) 8 c.a.sink.data.toNat := by
  obtain ⟨_, _, -, -, -, hrcx, -⟩ := hp.args
  have hr9 : reg c.m0 .r9 = c.a.sink.data := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hp.pre
    exact h
  obtain ⟨_, _, -, -, -, hrdx, -⟩ := hp.argRegions
  have W : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, (⟨0, o, 8, v⟩ : Write) ∈ mdW → v.eval (B.envAt k g s.data) = x →
      WordAt s.data.dmem (c.fr o) 8 x.toNat := fun {o v x} hw hx =>
    ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => by
      have h := frame_known hBr hA (hBw _ hw) i hi
      rwa [← c.fr_off o i, hx] at h)
  have num : ∀ {o j n : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ mdW → (g j).toNat = n →
      WordAt s.data.dmem (c.fr o) 8 n := fun {o j n} hw hn => hn ▸ W (x := g j) hw rfl
  have h2 : (g 2).toNat = c.a.start := (congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx
  have b4 : (B.envAt k g s.data).base 4 = reg c.m0 .rdi :=
    (Env.base_eq (regions_at (j := Reg64.rdi.idx) (n := 48) (by rw [hBr]; rfl))).trans (hA.fixed.regs .rdi)
  have b1 : (B.envAt k g s.data).base 1 = c.a.win :=
    (Env.base_eq (regions_at (j := Reg64.rdx.idx) (n := 33) (by rw [hBr]; rfl))).trans
      ((hA.fixed.regs .rdx).trans hrdx)
  have b7 : (B.envAt k g s.data).base 7 = it :=
    (Env.base_eq (regions_at (j := 81) (n := 1) (by rw [hBr]; rfl))).trans hT.addr
  have top : c.fbase + BitVec.ofNat 64 624 = rspOf c.m0 := BitVec.sub_add_cancel _ _
  refine ⟨fun q hq => ?_, fun y hy => ?_, W (v := .ptr 4 0) (by decide +kernel) ?_, fun y hy => ?_, ?_,
    W (v := .ptr 1 0) (by decide +kernel) ?_, W (v := .var 9) (by decide +kernel) ((hA.fixed.regs .r9).trans hr9)⟩
  · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (show NoWrap (rspOf c.m0) 8 from hp.geo.2.1) hq
    have hm : Mapped c.m0.dmem (rspOf c.m0) 8 := fun j hj => hp.stk_some (hp.fr_stk (by
      rw [← top, po_off]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)))
    have h := frame_known hBr hA (hBw ⟨0, 624, 8, .var 16⟩ (by decide +kernel)) i hi
    have e : rspOf c.m0 + BitVec.ofNat 64 i = c.fr (624 + i) := by
      rw [← top, po_off]
      rfl
    have h0 := ProverX64V3Clmul.Runtime.ReservePcsSeg.W8.of_ret hm i hi
    refine (congrArg _ e).trans (h.trans (Eq.trans ?_ h0.symm))
    show some (Sym.byteOf (g 16) i) = _
    rw [hA.fixed.ret, retOf_eq_word, Int64.toBitVec_ofBitVec]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact num (by decide +kernel) (congrArg BitVec.toNat (hA.fixed.regs .rbx))
    · exact num (by decide +kernel) (congrArg BitVec.toNat (hA.fixed.regs .r12))
    · exact num (by decide +kernel) (congrArg BitVec.toNat (hA.fixed.regs .r13))
    · exact num (by decide +kernel) (congrArg BitVec.toNat (hA.fixed.regs .r14))
    · exact num (by decide +kernel) (congrArg BitVec.toNat (hA.fixed.regs .r15))
    · exact num (by decide +kernel) (congrArg BitVec.toNat (hA.fixed.regs .rbp))
  · show (B.envAt k g s.data).base 4 + BitVec.ofInt 64 0 = _
    rw [b4, ProverX64V3Clmul.Trace.add_ofInt_zero]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact num (o := 32) (by decide +kernel) hT.logD
    · exact num (o := 72) (by decide +kernel) hT.num
    · exact num (o := 136) (by decide +kernel) h2
    · exact num (o := 64) (by decide +kernel) hT.deepStart
    · exact num (o := 168) (by decide +kernel) hT.maxG
  · have h : s.data.dmem.get? ((B.envAt k g s.data).base 7 + BitVec.ofNat 64 0) =
        some (Sym.byteOf ((Sym.lit 0).eval (B.envAt k g s.data)) 0) :=
      hA.m.known ⟨7, 0, 1, .lit 0⟩ (hBw _ (by decide +kernel)) 0 (by decide)
    rw [b7, show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at h
    exact h.trans (congrArg some (show Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide))
  · show (B.envAt k g s.data).base 1 + BitVec.ofInt 64 0 = _
    rw [b1, ProverX64V3Clmul.Trace.add_ofInt_zero]

/-- The frame's base at a cut, with RSP `8` above it. -/
theorem Call.midRsp {B : Cut2} (hBr : B.rs = gaRs) (hsp : B.S.reg .rsp = some (.ptr 0 8))
    {P : (Nat → BitVec 64) → MachineData → Prop} {rel : Option (BitVec 64 → Prop)} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s rel) :
    rspOf s.data = c.fbase + 8#64 := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (B.envAt k g s.data).base 0 = c.fbase :=
    (Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))).trans h17
  refine (hA.m.regs .rsp _ hsp).trans ?_
  show (B.envAt k g s.data).base 0 + BitVec.ofInt 64 8 = _
  rw [b0]
  rfl

/-- **`hand_over`'s start** (`Call.OverAt`) is the end of the part before it with no deep pass. -/
theorem Call.AtM.overAt (hp : Pre c) {s : MachineState} (h : c.AtM k it c1160m c.NoDeep s) :
    ∃ σ ls, c.OverAt it ls σ s.data := by
  obtain ⟨g, σ, ls, hA, L0, hrows⟩ := h
  obtain ⟨hT, hQ⟩ := hA.p
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := Call.midWords (B := c1160m) rfl (by decide +kernel) hp hA hT
  obtain ⟨r1, r2, r3, r4⟩ : c1160m.S.reg .rsp = some (.ptr 0 8) ∧ c1160m.S.reg .rdx = some (.var 26) ∧
      c1160m.S.reg .r13 = some (.var 87) ∧ c1160m.S.reg .rbp = some (.var 84) := by decide +kernel
  refine ⟨σ, ls, Call.midRsp rfl r1 hA, hT.df, (congrArg BitVec.toNat (hA.m.regs .rdx _ r2)).trans hT.deepStart,
    hQ.full, (hA.m.regs .r13 _ r3).trans hQ.vtable, ?_, w5, L0, hrows.codeword hp hQ.full, w6, w7, w1, w2, w3, _, ?_,
    w4⟩
  · exact (congrArg (fun x : BitVec 64 => x.toNat % 256) (hA.m.regs .rbp _ r4)).trans hQ.defer
  · rw [← hT.maxG]
    exact BitVec.isLt _

/-- **From directive 1021 to the dispatch or the inline call**, `Sc` bytes of stack for `__tls_get_addr`. -/
theorem Call.AtM.deepSet (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hP : TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) (hti : c.InTaskTls it) (hso : c.SinkOff it) (hC : c.j.Composes c.J c.H)
    (hSc : Sc + 624 ≤ c.S) {tb : BitVec 64} (htls : TlsGetAddrSpec c.rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    (he : it = tb + addrOf inTaskDtpoffLabel) {st : MachineState} (h : c.AtM k it c1021 c.Deep st)
    (hE : c.DeepEnv st.data.dmem) :
    Eventually (step1 Host.exe) (fun s => ∃ σ ls, c.DeepSet it ls σ s.data ∧
      ((s.pc = Host.addrOf (k + 1036) ∧ 2 ≤ c.a.windowRows / 2 ^ c.a.blockLog c.T ∧ 2 ≤ c.T) ∨
        (s.pc = Host.addrOf (k + 1149) ∧ (c.a.windowRows / 2 ^ c.a.blockLog c.T < 2 ∨ c.T = 1)))) st := by
  obtain ⟨g, σ, ls, hA, L0, hrows⟩ := h
  obtain ⟨hT, hD⟩ := hA.p
  obtain ⟨w1, w2, w3, w4, w5, -, -⟩ := Call.midWords (B := c1021) rfl (by decide +kernel) hp hA hT
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  obtain ⟨r1, r2, r3, r4⟩ : c1021.S.reg .rsp = some (.ptr 0 8) ∧
      c1021.S.reg .rdi = some (.label inTaskTlsIndexLabel) ∧ c1021.S.reg .r14 = some (.var 88) ∧
      c1021.S.reg .rbp = some (.var 84) := by decide +kernel
  have hsp : rspOf st.data = c.fbase + 8#64 := Call.midRsp rfl r1 hA
  have h14 : reg st.data .r14 = g 88 := hA.m.regs .r14 _ r3
  have hbp : reg st.data .rbp = g 84 := hA.m.regs .rbp _ r4
  have itR : ¬ InRange c.fbase 632 it := fun hx => hc.itStack (hp.fr_stk hx)
  have itGone : ¬ c.RtGone it := hp.regs_gone hit hin hs hc hit.2.1 (.inr rfl)
  have hwf : (dcEnv k c.fbase st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi => ?_, hp.fr_nw⟩, trivial⟩ fun r r' b b' n n' _ hne h1 h2 => ?_
    · have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
      exact L0.core.kept _ (hp.stk_gone hs hq) (hp.stk_some hq)
    · have hr : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      have hr' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
      exact absurd (show r = r' by omega) hne
  refine (deep_call hk hwf hA.pc hsp (hA.m.regs .rdi _ r2)).bind
    fun s1 ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ => ?_
  have L1 : c.LateM it σ ls s1.data.dmem := L0.write hp hit hin hs hc hcp q8 fun q hq => q9 q fun hx =>
    hq (.inl (Nat.lt_of_lt_of_le hx (by decide)))
  obtain ⟨d1, pc1⟩ := s1
  have q1 : pc1 = Kraken.label! "__tls_get_addr@PLT" := q1
  subst q1
  refine (L1.inTaskCall hp hsh hin hs hti hSc htls hplt q3 q4 (q7.trans hT.df)).bind
    fun s2 ⟨p1, p2, hdf2, hax, sv2, fr2, call, σ2, L2⟩ => ?_
  have it2 : s2.data.dmem.get? it = some 0 := (call it hc.itStack itGone).trans
    ((q9 it fun hx => itR (Nat.lt_of_lt_of_le hx (by decide))).trans w5)
  have ht14 : (reg s2.data .r14).toNat = c.a.windowRows / 2 ^ c.a.blockLog c.T := by
    rw [sv2 .r14 rfl]
    refine (congrArg BitVec.toNat (q6.trans h14)).trans hD.tasks
  refine (deep_flag hk (L2.flagEnv (tb := tb) hp hsh hin hs hc it2) (p1.trans q2) p2 hax he it2
    (L2.ready hp hsh hin).1.1 hp.T_lt).mono fun s3 ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8⟩, hdst⟩ =>
      ⟨σ2, ls, ?_, by rw [ht14] at hdst; exact hdst⟩
  have L3 : c.LateM it σ2 ls s3.data.dmem := L2.write hp hit hin hs hc hcp f6 fun q hq => f7 q fun hx =>
    hq (.inr (.inr hx))
  -- a byte of the frame above the call's slot
  have fr : ∀ i, 8 ≤ i → i < 632 →
      s3.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) = st.data.dmem.get? (c.fbase + BitVec.ofNat 64 i) :=
    fun i h8 hi => by
      refine (f7 _ fun hx => itR ?_).trans ((fr2 i hi).trans (q9 _ fun hx => ?_))
      · rw [← eq_one hx]
        exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
      · rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hx
        omega
  have word : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 632 → WordAt st.data.dmem (c.fr o) 8 v →
      WordAt s3.data.dmem (c.fr o) 8 v := fun {o v} ho hw => hw.of_agree fun i hi => by
    rw [show c.fr o = c.fbase + BitVec.ofNat 64 o from rfl, po_off]
    exact fr _ (by omega) (by omega)
  -- a byte that nobody writes
  have far : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ c.RtGone q → q ≠ it →
      s3.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 h3 =>
    (f7 q fun hx => h3 (eq_one hx)).trans ((call q h1 h2).trans (q9 q fun hx =>
      h1 (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))))
  have rows : c.RowsD s3.data.dmem := hrows.keep fun q hq => by
    obtain ⟨a1, a2⟩ := hp.window_quiet hin hq
    exact far _ a2 a1 fun e => (hp.regs_free hit hin hs hc (.inr e)).1 hq
  have hds := hp.ds_pos
  refine ⟨f1, f5.trans hdf2, (congrArg BitVec.toNat f3).trans ht14, ?_, f4, f8, L3,
    hE.keep fun i h40 hi _ => fr i (by omega) hi, hD.lt, rows,
    ⟨fun _ => rfl, fun q hq => ?_, fun y hy => word ?_ (w2 y hy), word (by decide) w3, c.ds, _, ?_, hds.2, ?_,
      fun _ => ⟨hds.1, hD.lt⟩, fun y hy => word ?_ (w4 y hy), rows⟩, fun q hq => L3.job_byte hp hP hso hC hq⟩
  · rw [f2, sv2 .rbp rfl]
    exact (congrArg (fun x : BitVec 64 => x.toNat % 256) (q5.trans hbp)).trans hD.defer
  · refine Eq.trans ?_ (w1 q hq)
    have top : c.fbase + BitVec.ofNat 64 624 = rspOf c.m0 := BitVec.sub_add_cancel _ _
    obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange (show NoWrap (rspOf c.m0) 8 from hp.geo.2.1) hq
    rw [← top, po_off]
    exact fr _ (by omega) (by omega)
  · revert y
    decide
  · exact Nat.le_max_right _ _
  · rw [← hT.maxG]
    exact BitVec.isLt _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl

end

end

#guard_axioms Call.midWords
#guard_axioms Call.AtM.overAt
#guard_axioms Call.AtM.deepSet

end ProverX64V3Clmul.Ntt.Transform
