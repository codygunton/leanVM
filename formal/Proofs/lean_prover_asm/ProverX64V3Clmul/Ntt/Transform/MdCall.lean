module

public import ProverX64V3Clmul.Ntt.Transform.MdRepl
import ProverX64V3Clmul.Ntt.Transform.MdEdge
import ProverX64V3Clmul.Ntt.HandOver.Rows
import ProverX64V3Clmul.Ntt.Transform.GaWords
import all ProverX64V3Clmul.Ntt.Transform.MdWalks
import ProverAsm.Commit.X64.Twiddle
import ProverAsm.Heavy

/-!
# `transform`: from 820 to 841 through `source::replicate`

- `Call.LateM.fnShared`: what `replicate`'s dispatch needs besides its precondition.
- `Call.fnRows`: after the call, the window holds the replicas of the lanes.
- `Call.s820t`: the run, from 820 after a transpose with no gathered pass (`Call.At820t`) to 841.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.Replicate (FnW FnPost FnSpec FnShared fnArgs)

set_option Elab.async false

public section

/-- A word in memory, read as a field element, has its bytes. -/
theorem ofLane_toBytes {d : DataMem} {a : BitVec 64} {v : K} (h : BytesAt d a v.toBytes) :
    (K.ofLane (UInt64.ofNat (wordOf d a 8))).toBytes = v.toBytes := by
  have hl : ∀ x : K, x.toBytes.length = 8 := fun x => ProverAsm.Commit.X64.RunLayers.length_wordBytes _
  have hm : Mapped d a 8 := fun i hi => by
    rw [h i (by rw [hl]; exact hi)]
    rfl
  apply List.ext_getElem?
  intro u
  by_cases hu : u < 8
  · rw [← ProverX64V3Clmul.Ntt.HandOver.byte_of_wordOf hm hu, h u (by rw [hl]; exact hu), List.getElem?_eq_getElem]
  · rw [List.getElem?_eq_none (by rw [hl]; omega), List.getElem?_eq_none (by rw [hl]; omega)]

section
variable [Host] {k : Nat} {c : Call} {Sr : Nat} {it : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat}
  {m m' : MachineData}

/-- **What the dispatch of `replicate` needs** besides its precondition, from the record. -/
theorem Call.LateM.fnShared (h : c.LateM it σ ls m.dmem) (hp : Pre c) (hit : c.ItOk it) (hsh : c.OffShared it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hv : c.MidRo it)
    (hS : Sr + 624 ≤ c.S) (hsp : rspOf m = c.fbase) (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel)
    (hz : m.dmem.get? it = some 0) {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ r ∈ rs, r = (c.a.w, 8 * (c.a.windowRows * c.a.numNtts))) :
    FnShared Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } rs (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) m := by
  rw [← he]
  have L := h.core
  have stk : ∀ q, scratchRet m Sr q → scratchRet c.m0 c.S q := fun q hq => (hp.callee_stk hS hsp hq).1
  have scrM : ∀ {q : BitVec 64}, ¬ InRegions (c.sc.regions c.T) q → ¬ c.RtGone q →
      ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      ¬ InRegions (({ c.sc with lines := ls } : Scratches).regions c.T ++ rs) q := fun h1 h2 h3 ⟨r, hr, hx⟩ => by
    rcases List.mem_append.mp hr with hr | hr
    · exact (L.scr_back ⟨r, hr, hx⟩).elim h1 h2
    · rw [hrs r hr] at hx
      exact h3 hx
  have itg := hp.regs_gone hit hin hs hc hit.2.1 (.inr rfl)
  have same : ∀ i < 16, m.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi =>
    L.mem _ (hv.indexOff _ (ProverAsm.Runtime.inRange_ofLt hi))
  obtain ⟨im, inw, iw⟩ := hv.index
  refine ⟨fun q hq hx => (L.scr_back hq).elim (fun h1 => hs.scr q h1 (stk q hx)) (hp.stk_gone hs (stk q hx)),
    ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi => ?_,
    ⟨fun hx => hc.itStack (stk _ hx), fun ho => itg (L.own _ ho),
      fun l hl i hi hx => hit.2.2.2 l hl i hi (eq_one hx).symm,
      scrM hc.itScr itg (hp.regs_free hit hin hs hc (.inr rfl)).1⟩,
    fun hx => hcp.it (h.bytes_back hp hsh hin hx).1, hs.itRo, ⟨fun i hi => ?_, inw, iw.of_agree fun i hi => ?_⟩,
    fun q hq hx => hv.indexOff q hq (.inl (.inr (.inr (.inl (stk q hx))))), fun q hq => ?_⟩
  · obtain rfl : i = 0 := by omega
    rwa [show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _]
  · rw [same i hi]
    exact im i hi
  · have := same (8 + i) (by omega)
    rwa [← po_off] at this
  · have hn := hv.vt q hq
    have hg : ¬ c.RtGone q := fun hx => hn (.inl (.inr (.inr (.inr (.inl hx)))))
    exact ⟨fun ho => hg (L.own q ho), fun hx => hn (.inl (.inr (.inr (.inl (stk q hx))))),
      scrM (fun hx => hn (.inl (.inr (.inr (.inr (.inr (.inl hx))))))) hg fun hx => hn (.inl (.inr (.inl hx))),
      fun e => hn (.inl (.inl (.inr (.inr (by rw [e]; exact BarFix.self _))))),
      fun hx => hv.vtPool q hq (h.bytes_back hp hsh hin hx).1⟩

/-- A byte of the window is none that `replicate` writes besides. -/
theorem Call.LateRt.window_fnW (L : c.LateRt (c.LateS it) σ ls m.dmem) (hp : Pre c) (hS : Sr + 624 ≤ c.S)
    (hsp : rspOf m = c.fbase) {q : BitVec 64} (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    ¬ FnW Sr σ c.T c.pool c.wp { c.sc with lines := ls } m q := by
  obtain ⟨-, -, hwf⟩ := hp.window_facts
  obtain ⟨a1, a2, -, a4, a5, a6⟩ := hwf q hq
  have hg := not_gone a2 a5 a4
  rintro (hx | hx | hx | ⟨hT, hx⟩)
  · exact a1 (hp.callee_stk hS hsp (BarFix.toRet hx)).1
  · exact hg (L.rtMem_gone hx)
  · exact (L.scr_back hx).elim a4 hg
  · exact hp.late_bytes hT a6 (hx.imp_right fun hx => hx.imp_left (lateMem_same L.threads))

/-- **After the call, the window holds the replicas** of the message that its first rows held. -/
theorem Call.fnRows (L : c.LateRt (c.LateS it) σ ls m.dmem) (hp : Pre c)
    (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start)
    (hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start = c.a.start) (hS : Sr + 624 ≤ c.S)
    (hsp : rspOf m = c.fbase) (hdi : reg m .rdi = c.a.w) (hdx : reg m .rdx = 0) (ht : c.TilesAt m.dmem)
    (hpost : FnPost c.rt Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } c.a.numNtts 0 c.a.windowRows
      (2 ^ (c.a.N - c.a.start)) [] m m') : c.RowsD m'.dmem := by
  obtain ⟨hnw, -, -⟩ := hp.window_facts
  obtain ⟨-, -, -, -, -, -, hsame⟩ := hpost
  have hrows := hp.rows_full hrl
  have h2 : 0 < 2 ^ (c.a.N - c.a.start) := Nat.two_pow_pos _
  refine Call.RowsD.of_replicas hp hrl hds fun r hr l hl => ?_
  have hW := bytesAt_writeWin (d := m.dmem) (w := c.a.w) (firstRow := 0)
    (f := ProverAsm.Model.Ntt.replicate none c.a.numNtts (2 ^ (c.a.N - c.a.start)) 0 c.a.windowRows
      (winBuf m.dmem c.a.w c.a.numNtts 0)) (Nat.le_trans (Nat.le_add_left _ _) hnw) hr hl
  have hval : ProverAsm.Model.Ntt.replicate none c.a.numNtts (2 ^ (c.a.N - c.a.start)) 0 c.a.windowRows
      (winBuf m.dmem c.a.w c.a.numNtts 0) (0 + r) l =
      winBuf m.dmem c.a.w c.a.numNtts 0 (r % 2 ^ (c.a.N - c.a.start)) l := by
    rw [ProverAsm.Model.Ntt.replicate_eq none _ _ _ _ hp.num_pos h2
      (by rw [hrows]; exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _)) _ _ _ (Nat.zero_le _) (by omega) hl]
    simp only [ProverAsm.Model.Ntt.msgWord, Nat.zero_add, Nat.sub_zero]
    rw [Nat.mul_comm, Nat.mul_add_div hp.num_pos, Nat.div_eq_of_lt hl, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hl]
  have hrow := ht.row hp (Nat.mod_lt r h2) hl
  rw [hval] at hW
  have hb : (winBuf m.dmem c.a.w c.a.numNtts 0 (r % 2 ^ (c.a.N - c.a.start)) l).toBytes =
      ((c.a.lane l).getD (r % 2 ^ (c.a.N - c.a.start)) 0).toBytes := ofLane_toBytes hrow
  rw [hb] at hW
  intro j hj
  have hj8 : j < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hj
  have ea : winAddr c.a.w c.a.numNtts 0 (0 + r) l = off c.a.w (8 * (r * c.a.numNtts + l)) := by
    rw [winAddr, Nat.zero_add, Nat.sub_zero]
  have hle : (r + 1) * c.a.numNtts ≤ c.a.windowRows * c.a.numNtts := Nat.mul_le_mul_right _ hr
  rw [Nat.succ_mul] at hle
  have hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))
      (off c.a.w (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j) := by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverAsm.Runtime.inRange_ofLt (by omega)
  have hs := hsame _ (L.window_fnW hp hS hsp hq)
  simp only [hdi, hdx, ite_true] at hs
  rw [hs, ← ea]
  exact hW j hj

omit [Host] in
/-- `c820t`'s state does not read the return address. -/
theorem c820c_free : stFree none c820t.S = true := by
  decide +kernel

omit [Host] in
/-- The walk to the call writes the return address alone. -/
theorem w820t_w : writesWithin w820t.S0 [(0, 0, 8)] = true ∧ writesWithin w820t.S0 dirtyG = true := by
  decide +kernel

/-- **From 820 to 841 through `replicate`**, after a transpose with no gathered pass, under `replicate`'s contract for
`Sr` bytes of stack. -/
theorem Call.s820t (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hv : c.MidRo it)
    (hS : Sr + 624 ≤ c.S) (hF : FnSpec c.rt Sr c.cell (c.sc.tbs 0) c.sc.off)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel)
    (hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.start) {s : MachineState} (h : c.At820t k it s) :
    Eventually (step1 Host.exe) (c.AtM k it c841 (fun _ => True)) s := by
  obtain ⟨g, σ, ls, hA0, hL⟩ := h
  have hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c820c (c.TiledAt it) g s (rtRel c.RtGone) :=
    ⟨hA0.pc, hA0.fixed, ⟨hA0.wf.noWrap, hA0.wf.mapped, hA0.wf.disjointOf⟩, Match.ret hA0.m c820c_free, hA0.kept,
      hA0.frame, hA0.outer, hA0.born, hA0.p⟩
  have hT := hA.p
  have hrl := hT.plan.noLanes
  have hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start = c.a.start :=
    Nat.le_antisymm hds (by unfold planDeepStart; exact Nat.le_max_right _ _)
  obtain ⟨_, _, -, hrdx, hwin, hrcx, hsN, hN63, -⟩ := hp.args
  have h17 : g 17 = c.fbase := by
    show g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
  obtain ⟨hok, hcov⟩ := w820t_0
  have r0 : (c820c.envAt k g s.data).regions[0]? = some (g 17, fsz + 8) := rfl
  have b1 : (c820c.envAt k g s.data).base 1 = c.a.win := by
    have h1 : (c820c.envAt k g s.data).base 1 = g Reg64.rdx.idx :=
      Env.base_eq (regions_at (j := Reg64.rdx.idx) (n := 33) rfl)
    rw [h1, hA.fixed.regs .rdx]
    exact hrdx
  -- the header's words
  have hd : ∀ {o v : Nat}, o + 8 ≤ 33 → UsizeAt c.m0.dmem (off c.a.win o) v →
      (c820c.envAt k g s.data).load 1 o 8 = BitVec.ofNat 64 v := fun {o v} ho hu => by
    refine ProverAsm.Commit.X64.Twiddle.UsizeAt.load ?_
    rw [b1]
    refine ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => ?_
    have hq : InRange c.a.win 33 (off c.a.win o + BitVec.ofNat 64 i) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
    exact hL.core.mem _ fun hx => hp.header_off hit hin hs hc (Nat.lt_of_lt_of_le hq (by decide))
      (by rw [hrdx]; exact hq) (.inl hx)
  have l0 := hd (o := 0) (by decide) (by rw [show off c.a.win 0 = c.a.win from BitVec.add_zero _]; exact hwin.1)
  have l8 := hd (o := 8) (by decide) hwin.2.1
  refine At2.walk (cuts := mCuts) (jt := jt) hk hA w820t ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept s.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hL1 : c.Late it σ ls st1.data.dmem := hL.write hp hrl hit hin hs hc hcp hk1
    ((hm.sameOutside_within hA.wf w820t_w.2).mono fun a ha =>
      Call.wd_of_lim (k := k) (A := c820c) rfl h17 h8 hT.addr ha)
  have hM := hL1.toM
  have L := hM.core
  obtain ⟨rsp0, rdi0, rsi0, rdx0, rcx0⟩ := w820t_regs
  have hsp : rspOf st1.data = c.fbase := by
    have h0 : rspOf st1.data = (c820c.envAt k g s.data).base 0 + BitVec.ofInt 64 0 := hm.regs .rsp _ rsp0
    rw [h0, Env.base_eq r0, h17, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdi : reg st1.data .rdi = c.a.w := by
    have h0 : reg st1.data .rdi = (c820c.envAt k g s.data).load 1 0 8 := hm.regs .rdi _ rdi0
    rw [h0, l0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsi : (reg st1.data .rsi).toNat = c.a.windowRows * c.a.numNtts := by
    have h0 : reg st1.data .rsi = (c820c.envAt k g s.data).load 1 8 8 := hm.regs .rsi _ rsi0
    rw [h0, l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwin.2.1.1]
  have hdx : reg st1.data .rdx = 0 := hm.regs .rdx _ rdx0
  have hcx : (reg st1.data .rcx).toNat = 2 ^ (c.a.N - c.a.start) * c.a.numNtts := by
    have h0 : reg st1.data .rcx = BinOp.apply .shr .W64 ((c820c.envAt k g s.data).load 1 8 8) (g 2) :=
      hm.regs .rcx _ rcx0
    have h2 : g 2 = BitVec.ofNat 64 c.a.start :=
      ofNat_of_toNat ((congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx)
    have hd2 : c.a.windowRows * c.a.numNtts / 2 ^ c.a.start = 2 ^ (c.a.N - c.a.start) * c.a.numNtts := by
      refine Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _) ?_
      rw [hp.rows_full hrl, Nat.mul_right_comm, ← Nat.pow_add, Nat.sub_add_cancel hsN]
    rw [h0, h2, l8, shr_nat (by omega) hwin.2.1.1, hd2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [← hd2]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hwin.2.1.1
  -- `IN_TASK`'s byte
  have hz : st1.data.dmem.get? it = some 0 := by
    have b7 : (c820c.envAt k g s.data).base 7 = g 81 := Env.base_eq (regions_at (j := 81) (n := 1) rfl)
    have h0 : s.data.dmem.get? ((c820c.envAt k g s.data).base 7 + BitVec.ofNat 64 (0 + 0)) =
        some (Sym.byteOf (BitVec.ofNat 64 0) 0) := hA.m.known ⟨7, 0, 1, .lit 0⟩ (by decide +kernel) 0 (by decide)
    rw [b7, hT.addr, show it + BitVec.ofNat 64 (0 + 0) = it from BitVec.add_zero _] at h0
    refine (hm.sameOutside_within hA.wf w820t_w.1 it fun ⟨q, hq, b, sz, hb, h1, h2⟩ => hit.1 ?_).trans h0
    rw [List.mem_singleton.mp hq] at hb h1 h2
    have hb' : some (g 17, fsz + 8) = some (b, sz) := r0.symm.trans hb
    cases hb'
    rw [h17] at h1 h2
    exact ⟨_, List.mem_cons_self, inR (Nat.le_trans (Nat.le_add_right _ _) h1) (Nat.lt_of_lt_of_le h2 (by
      show c.fbase.toNat + 8 ≤ c.fbase.toNat + 640
      omega))⟩
  have hpre : ReplicateFnPre c.rt Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } c.a.numNtts c.a.windowRows
      (2 ^ (c.a.N - c.a.start)) [] st1.data ∧
      FnShared Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } (fnArgs c.a.numNtts c.a.windowRows [] st1.data)
        (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) st1.data := by
    refine ⟨hM.fnPre hp hrl hsh hin hs hv hS hsp (hm.df.trans hT.df) hdi hsi hcx hdx,
      hM.fnShared hp hit hsh hin hs hc hcp hv hS hsp he hz fun r hr => ?_⟩
    simp only [fnArgs, hdx, ite_true, hdi, winRegion, List.mem_singleton] at hr
    exact hr
  have quiet : ∀ {q : BitVec 64}, InRegions c.regs q ∨ q = it →
      ¬ (FnW Sr σ c.T c.pool c.wp { c.sc with lines := ls } st1.data q ∨
        InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) := fun hq hx =>
    hx.elim (hp.regs_fnW hit harg hsh hin hs hc hcp hS hsp L hq) (hp.regs_free hit hin hs hc hq).1
  refine (At2.callS (Stp := fun _ => False) (B := c841) (H' := fun _ _ => False)
    (P' := fun g d => (c.MidAt it g d ∧ True) ∧ ∃ σ2 ls2, c.LateM it σ2 ls2 d.dmem ∧ c.RowsD d.dmem) hA hm hpc
    (fun m hm => (hF σ c.T c.pool c.wp { c.sc with lines := ls } c.a.numNtts 0 c.a.windowRows (2 ^ (c.a.N - c.a.start))
      [] rfl rfl m hm).mono fun _ => .inl)
    hpre rfl (Rc := fun q => FnW Sr σ c.T c.pool c.wp { c.sc with lines := ls } st1.data q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) hok fun st2 hpost => ?_).mono
    fun s2 hB => hB.elim (fun hB => ⟨_, hB.p.2.choose, hB.p.2.choose_spec.choose, { hB with p := hB.p.1 },
      hB.p.2.choose_spec.choose_spec⟩) False.elim
  have eg : gC [] [] [] (c820c.envAt k g s.data) st2.data = g := funext fun _ => rfl
  have hrowsD := Call.fnRows L hp hrl hds hS hsp hdi hdx hL1.core.out hpost
  obtain ⟨σ2, ls2, hM2⟩ := hM.fnPost hp hS hsp hdi hpost
  obtain ⟨σ', ls', ⟨⟨-, -, -, -, -, -, -, -⟩, ⟨hsaved, hkept⟩, hdf2, -⟩, -, -, -, hsame⟩ := hpost
  rw [eg]
  refine ⟨⟨fun q hq => ?_, fun q hq => ?_, fun r b n hr i hi hx => ?_, hkept.map_rt (f := fun R a =>
      (FnW Sr σ c.T c.pool c.wp { c.sc with lines := ls } st1.data a ∨
        InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) a) ∧ (R a ∨ Unm c.m0 a))
      fun _ hx => ⟨.inl (.inr (.inl hx)), .inl (L.rtMem_gone hx)⟩, hsaved⟩, fun x hx => absurd hx List.not_mem_nil,
    fresh2_none (by decide), fun q hq => ?_, fun q hq => absurd hq List.not_mem_nil, fun a h => ?_,
    ⟨⟨hdf2, hT.plan.logD, hT.plan.deepStart, hT.plan.maxG, hT.plan.num, hT.addr, hT.stk, hT.tls⟩, trivial⟩, σ2, ls2,
    hM2, hrowsD⟩
  · refine (hsame q fun hx => hq (.inr (.inl (.inl hx)))).trans ?_
    rw [hdi]
    exact writeWin_off hp.window_facts.1 fun hx => hq (.inr (.inl (.inr hx)))
  · exact .inl fun hr => quiet (.inl hr) hq
  · refine quiet ?_ hx
    by_cases hb : r ∈ c820c.born
    · have hb : r ∈ [7] := hb
      obtain rfl := List.mem_singleton.mp hb
      have h7 : (c820c.envAt k g s.data).regions[7]? = some (g 81, 1) := rfl
      have hb1 : (g 81, 1) = (b, n) := Option.some.inj (h7.symm.trans hr)
      cases hb1
      obtain rfl : i = 0 := by omega
      exact .inr ((BitVec.add_zero _).trans hT.addr)
    · exact .inl (Classical.not_not.mp (hA.outer r b n hr hb i hi))
  · exact mid_alias (k := k) (B := c841) rfl rfl hT.stk q hq
  · rcases covered_cov (H' := fun _ => False) (gC_gok [] [] [] (c820c.envAt k g s.data) st2.data) hcov
      (fun _ h => h) a h with h | h
    · rw [eg] at h
      exact .inl h
    · exact h.elim


/-- **`Call.s820t` to its call of `replicate`, with the return's continuation** (BETWEEN-ALTLIB, C3): the run reaches
the call `st1`, from which every return `st2` of `replicate` (its place 841, RSP `8` above, `FnPost`) is at cut `c841`
(`At2.call_result`). No contract of `replicate` is asked: the stretch that follows the real run ends inside it, and
the return comes from the site's own end. The proof is `Call.s820t`'s with `At2.call_result` for `At2.callS`. -/
theorem Call.s820t_ret (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hsh : c.OffShared it)
    (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) (hv : c.MidRo it)
    (hS : Sr + 624 ≤ c.S)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel)
    (hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.start) {s : MachineState} (h : c.At820t k it s) :
    Eventually (step1 Host.exe) (fun st1 => ∃ σ ls,
      (ReplicateFnPre c.rt Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } c.a.numNtts c.a.windowRows
        (2 ^ (c.a.N - c.a.start)) [] st1.data ∧
      FnShared Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } (fnArgs c.a.numNtts c.a.windowRows [] st1.data)
        (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) st1.data) ∧
      ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 841) → rspOf st2.data = rspOf st1.data + 8#64 →
      FnPost c.rt Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } c.a.numNtts 0 c.a.windowRows
        (2 ^ (c.a.N - c.a.start)) [] st1.data st2.data → c.AtM k it c841 (fun _ => True) st2) s := by
  obtain ⟨g, σ, ls, hA0, hL⟩ := h
  have hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c820c (c.TiledAt it) g s (rtRel c.RtGone) :=
    ⟨hA0.pc, hA0.fixed, ⟨hA0.wf.noWrap, hA0.wf.mapped, hA0.wf.disjointOf⟩, Match.ret hA0.m c820c_free, hA0.kept,
      hA0.frame, hA0.outer, hA0.born, hA0.p⟩
  have hT := hA.p
  have hrl := hT.plan.noLanes
  have hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start = c.a.start :=
    Nat.le_antisymm hds (by unfold planDeepStart; exact Nat.le_max_right _ _)
  obtain ⟨_, _, -, hrdx, hwin, hrcx, hsN, hN63, -⟩ := hp.args
  have h17 : g 17 = c.fbase := by
    show g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
  obtain ⟨hok, hcov⟩ := w820t_0
  have r0 : (c820c.envAt k g s.data).regions[0]? = some (g 17, fsz + 8) := rfl
  have b1 : (c820c.envAt k g s.data).base 1 = c.a.win := by
    have h1 : (c820c.envAt k g s.data).base 1 = g Reg64.rdx.idx :=
      Env.base_eq (regions_at (j := Reg64.rdx.idx) (n := 33) rfl)
    rw [h1, hA.fixed.regs .rdx]
    exact hrdx
  -- the header's words
  have hd : ∀ {o v : Nat}, o + 8 ≤ 33 → UsizeAt c.m0.dmem (off c.a.win o) v →
      (c820c.envAt k g s.data).load 1 o 8 = BitVec.ofNat 64 v := fun {o v} ho hu => by
    refine ProverAsm.Commit.X64.Twiddle.UsizeAt.load ?_
    rw [b1]
    refine ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => ?_
    have hq : InRange c.a.win 33 (off c.a.win o + BitVec.ofNat 64 i) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
    exact hL.core.mem _ fun hx => hp.header_off hit hin hs hc (Nat.lt_of_lt_of_le hq (by decide))
      (by rw [hrdx]; exact hq) (.inl hx)
  have l0 := hd (o := 0) (by decide) (by rw [show off c.a.win 0 = c.a.win from BitVec.add_zero _]; exact hwin.1)
  have l8 := hd (o := 8) (by decide) hwin.2.1
  refine At2.walk (cuts := mCuts) (jt := jt) hk hA w820t ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept s.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hL1 : c.Late it σ ls st1.data.dmem := hL.write hp hrl hit hin hs hc hcp hk1
    ((hm.sameOutside_within hA.wf w820t_w.2).mono fun a ha =>
      Call.wd_of_lim (k := k) (A := c820c) rfl h17 h8 hT.addr ha)
  have hM := hL1.toM
  have L := hM.core
  obtain ⟨rsp0, rdi0, rsi0, rdx0, rcx0⟩ := w820t_regs
  have hsp : rspOf st1.data = c.fbase := by
    have h0 : rspOf st1.data = (c820c.envAt k g s.data).base 0 + BitVec.ofInt 64 0 := hm.regs .rsp _ rsp0
    rw [h0, Env.base_eq r0, h17, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdi : reg st1.data .rdi = c.a.w := by
    have h0 : reg st1.data .rdi = (c820c.envAt k g s.data).load 1 0 8 := hm.regs .rdi _ rdi0
    rw [h0, l0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsi : (reg st1.data .rsi).toNat = c.a.windowRows * c.a.numNtts := by
    have h0 : reg st1.data .rsi = (c820c.envAt k g s.data).load 1 8 8 := hm.regs .rsi _ rsi0
    rw [h0, l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwin.2.1.1]
  have hdx : reg st1.data .rdx = 0 := hm.regs .rdx _ rdx0
  have hcx : (reg st1.data .rcx).toNat = 2 ^ (c.a.N - c.a.start) * c.a.numNtts := by
    have h0 : reg st1.data .rcx = BinOp.apply .shr .W64 ((c820c.envAt k g s.data).load 1 8 8) (g 2) :=
      hm.regs .rcx _ rcx0
    have h2 : g 2 = BitVec.ofNat 64 c.a.start :=
      ofNat_of_toNat ((congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx)
    have hd2 : c.a.windowRows * c.a.numNtts / 2 ^ c.a.start = 2 ^ (c.a.N - c.a.start) * c.a.numNtts := by
      refine Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _) ?_
      rw [hp.rows_full hrl, Nat.mul_right_comm, ← Nat.pow_add, Nat.sub_add_cancel hsN]
    rw [h0, h2, l8, shr_nat (by omega) hwin.2.1.1, hd2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [← hd2]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hwin.2.1.1
  -- `IN_TASK`'s byte
  have hz : st1.data.dmem.get? it = some 0 := by
    have b7 : (c820c.envAt k g s.data).base 7 = g 81 := Env.base_eq (regions_at (j := 81) (n := 1) rfl)
    have h0 : s.data.dmem.get? ((c820c.envAt k g s.data).base 7 + BitVec.ofNat 64 (0 + 0)) =
        some (Sym.byteOf (BitVec.ofNat 64 0) 0) := hA.m.known ⟨7, 0, 1, .lit 0⟩ (by decide +kernel) 0 (by decide)
    rw [b7, hT.addr, show it + BitVec.ofNat 64 (0 + 0) = it from BitVec.add_zero _] at h0
    refine (hm.sameOutside_within hA.wf w820t_w.1 it fun ⟨q, hq, b, sz, hb, h1, h2⟩ => hit.1 ?_).trans h0
    rw [List.mem_singleton.mp hq] at hb h1 h2
    have hb' : some (g 17, fsz + 8) = some (b, sz) := r0.symm.trans hb
    cases hb'
    rw [h17] at h1 h2
    exact ⟨_, List.mem_cons_self, inR (Nat.le_trans (Nat.le_add_right _ _) h1) (Nat.lt_of_lt_of_le h2 (by
      show c.fbase.toNat + 8 ≤ c.fbase.toNat + 640
      omega))⟩
  have hpre : ReplicateFnPre c.rt Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } c.a.numNtts c.a.windowRows
      (2 ^ (c.a.N - c.a.start)) [] st1.data ∧
      FnShared Sr σ c.T c.pool c.wp c.cell { c.sc with lines := ls } (fnArgs c.a.numNtts c.a.windowRows [] st1.data)
        (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) st1.data := by
    refine ⟨hM.fnPre hp hrl hsh hin hs hv hS hsp (hm.df.trans hT.df) hdi hsi hcx hdx,
      hM.fnShared hp hit hsh hin hs hc hcp hv hS hsp he hz fun r hr => ?_⟩
    simp only [fnArgs, hdx, ite_true, hdi, winRegion, List.mem_singleton] at hr
    exact hr
  have quiet : ∀ {q : BitVec 64}, InRegions c.regs q ∨ q = it →
      ¬ (FnW Sr σ c.T c.pool c.wp { c.sc with lines := ls } st1.data q ∨
        InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) := fun hq hx =>
    hx.elim (hp.regs_fnW hit harg hsh hin hs hc hcp hS hsp L hq) (hp.regs_free hit hin hs hc hq).1
  refine .done _ ⟨σ, ls, hpre, fun st2 hpc2 hsp2 hpost => ?_⟩
  refine (fun hB => ⟨_, hB.p.2.choose, hB.p.2.choose_spec.choose, { hB with p := hB.p.1 },
      hB.p.2.choose_spec.choose_spec⟩) (At2.call_result (B := c841) (H' := fun _ _ => False)
    (P' := fun g d => (c.MidAt it g d ∧ True) ∧ ∃ σ2 ls2, c.LateM it σ2 ls2 d.dmem ∧ c.RowsD d.dmem) hA hm rfl
    (Rc := fun q => FnW Sr σ c.T c.pool c.wp { c.sc with lines := ls } st1.data q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) hok hpc2 hsp2 hpost fun st2 hpost => ?_)
  have eg : gC [] [] [] (c820c.envAt k g s.data) st2.data = g := funext fun _ => rfl
  have hrowsD := Call.fnRows L hp hrl hds hS hsp hdi hdx hL1.core.out hpost
  obtain ⟨σ2, ls2, hM2⟩ := hM.fnPost hp hS hsp hdi hpost
  obtain ⟨σ', ls', ⟨⟨-, -, -, -, -, -, -, -⟩, ⟨hsaved, hkept⟩, hdf2, -⟩, -, -, -, hsame⟩ := hpost
  rw [eg]
  refine ⟨⟨fun q hq => ?_, fun q hq => ?_, fun r b n hr i hi hx => ?_, hkept.map_rt (f := fun R a =>
      (FnW Sr σ c.T c.pool c.wp { c.sc with lines := ls } st1.data a ∨
        InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) a) ∧ (R a ∨ Unm c.m0 a))
      fun _ hx => ⟨.inl (.inr (.inl hx)), .inl (L.rtMem_gone hx)⟩, hsaved⟩, fun x hx => absurd hx List.not_mem_nil,
    fresh2_none (by decide), fun q hq => ?_, fun q hq => absurd hq List.not_mem_nil, fun a h => ?_,
    ⟨⟨hdf2, hT.plan.logD, hT.plan.deepStart, hT.plan.maxG, hT.plan.num, hT.addr, hT.stk, hT.tls⟩, trivial⟩, σ2, ls2,
    hM2, hrowsD⟩
  · refine (hsame q fun hx => hq (.inr (.inl (.inl hx)))).trans ?_
    rw [hdi]
    exact writeWin_off hp.window_facts.1 fun hx => hq (.inr (.inl (.inr hx)))
  · exact .inl fun hr => quiet (.inl hr) hq
  · refine quiet ?_ hx
    by_cases hb : r ∈ c820c.born
    · have hb : r ∈ [7] := hb
      obtain rfl := List.mem_singleton.mp hb
      have h7 : (c820c.envAt k g s.data).regions[7]? = some (g 81, 1) := rfl
      have hb1 : (g 81, 1) = (b, n) := Option.some.inj (h7.symm.trans hr)
      cases hb1
      obtain rfl : i = 0 := by omega
      exact .inr ((BitVec.add_zero _).trans hT.addr)
    · exact .inl (Classical.not_not.mp (hA.outer r b n hr hb i hi))
  · exact mid_alias (k := k) (B := c841) rfl rfl hT.stk q hq
  · rcases covered_cov (H' := fun _ => False) (gC_gok [] [] [] (c820c.envAt k g s.data) st2.data) hcov
      (fun _ h => h) a h with h | h
    · rw [eg] at h
      exact .inl h
    · exact h.elim

end

end

#guard_axioms Call.s820t
#guard_axioms Call.s820t_ret

end ProverX64V3Clmul.Ntt.Transform
