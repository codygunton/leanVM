module

public import ProverX64V3Clmul.Ntt.Transform.WpPasses
public import ProverX64V3Clmul.Ntt.Transform.LoRoom
public import ProverX64V3Clmul.Ntt.GatheredRun.Lone
public meta import ProverX64V3Clmul.Ntt.Transform.PoJoin
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: the inline call of a pass whose source is in the window (728 to 452)

With one thread, or for a pass of one task, `transform` calls the pass's task closure itself, for every task. The claim
runs on the program's own steps (`GatheredRun.lone_win`), in the room that the frame gives (`LoRoom.lean`): the closure
and the dispatch of one worker take `S + 1384` bytes of the call's stack.

- `Call.lone_srcSite`: the closure's site there.
- `Call.LateP.lone`: the record after the claim.
- `Call.PassEnv.inlRuns`: `Call.InlRuns`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun
open ProverAsm.Contract.Commit.TransformJobs (vtEntry)

set_option Elab.async false

@[expose] public section

/-- The machine at the call's return: no region, RSP and R12 by name. -/
def retS : SState := initRo [] [] []

sym_walk w729 := run AdditiveNttF64Transform.code jt [452] 729 retS

sym_walk wInl := run AdditiveNttF64Transform.code jt [729] c728.i c728.S

section
variable [Kraken.Labels]

/-- The claim's dispatch, `S` bytes of stack for it, from the closure's entry `e`. -/
abbrev Call.ldisp (c : Call) (Stp : MachineState → Prop) (s S : Nat) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (e : MachineData) : Disp :=
  loneDisp c.rt S c.sc.tbs c.sc.off (c.winJob s) c.cell σ ls e Stp

end

end

public section

theorem w729_regs : w729.S0.reg .rsp = some (.reg .rsp) ∧ w729.S0.reg .r12 = some (.reg .r12) ∧
    ProverX64V3Clmul.Trace.writesIn [] w729.S0 = true := by
  decide +kernel

/-- The registers at the closure's entry, and the call's one write. -/
theorem wInl_regs : wInl.S0.reg .rsp = some (.ptr 0 0) ∧ wInl.S0.reg .rdi = some (.ptr 0 216) ∧
    wInl.S0.reg .rsi = some (.lit 0) ∧ wInl.S0.reg .rdx = some (.var 87) ∧ wInl.S0.reg .r12 = some (.var 83) ∧
    writesWithin wInl.S0 limRet = true := by
  decide +kernel

section
variable [Host] {Stp : MachineState → Prop} {k S : Nat} {c : Call} {it ev tb : BitVec 64} {s : Nat} {inP stream : Bool} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {st : MachineState} {R : BitVec 64 → Prop} {e : MachineData} {d : DataMem}

/-- **The return's jump** (729): to 452, with the registers and memory kept. -/
theorem ret_729 (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hpc : st.pc = Host.addrOf (k + 729)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 452) ∧ rspOf st'.data = rspOf st.data ∧
      reg st'.data .r12 = reg st.data .r12 ∧ st'.data.df = st.data.df ∧
      ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  have hwf : ({ Env.ofMachine st.data [] with roRegions := [] } : Env).WFRo :=
    ⟨fun r b n h => by simp [Env.ofMachine] at h, fun r b n h => by simp [Env.ofMachine] at h,
      fun r r' b b' n n' _ _ h => by simp [Env.ofMachine] at h⟩
  have hm0 : Match { Env.ofMachine st.data [] with roRegions := [] } retS st.data :=
    match_ofMachine_ro trivial trivial trivial trivial trivial
  obtain ⟨h1, h2, h3⟩ := w729_regs
  refine walk_then hk w729 hwf ⟨trivial, trivial⟩ hpc hm0 ⟨fun st' ⟨hm, _, hpc'⟩ => .done _ ⟨hpc', hm.regs .rsp _ h1,
    hm.regs .r12 _ h2, hm.df, fun q => ?_⟩, trivial⟩
  exact ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf h3 fun r hr => absurd hr List.not_mem_nil

/-! ## The closure's entry -/

/-- **The inline call's one step**: the machine is at the closure's entry `e`, with the return address 729. -/
theorem Call.inl_enter (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c728 P g st (rtRel R)) :
    Eventually (step1 Host.exe) (fun e => e.pc = vtEntry gatheredRunVtableLabel ∧
      retOf e.data = Host.addrOf (k + 729) ∧ rspOf e.data = c.fbase ∧ reg e.data .rdi = c.fr 216 ∧
      reg e.data .rsi = 0 ∧ reg e.data .rdx = g 87 ∧ reg e.data .r12 = g 83 ∧ e.data.df = st.data.df ∧
      Kept st.data.dmem e.data.dmem ∧ SameOutside st.data.dmem e.data.dmem (InRange c.fbase 8)) st := by
  obtain ⟨h17, -⟩ := fixed_vals hA
  have r0 : (c728.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) :=
    regions_at (A := c728) (r := 0) (j := 17) (n := fsz + 8) rfl
  have b0 : (c728.envAt k g st.data).base 0 = c.fbase := (Env.base_eq r0).trans h17
  obtain ⟨w0, w1, w2, w3, w4, hw⟩ := wInl_regs
  refine At2.walk (cuts := [729]) (jt := jt) hk hA wInl ⟨rfl, trivial⟩ ⟨fun e ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  have hsp : rspOf e.data = (c728.envAt k g st.data).base 0 + BitVec.ofInt 64 0 := hm.regs .rsp _ w0
  have hdi : reg e.data .rdi = (c728.envAt k g st.data).base 0 + BitVec.ofInt 64 216 := hm.regs .rdi _ w1
  have hsi : reg e.data .rsi = BitVec.ofNat 64 0 := hm.regs .rsi _ w2
  have hdx : reg e.data .rdx = g 87 := hm.regs .rdx _ w3
  refine ⟨hpc.1.trans runEntry_eq.symm, hpc.2, ?_, ?_, hsi, hdx, hm.regs .r12 _ w4, hm.df,
    hm.kept_ro hA.wf, ?_⟩
  · rw [hsp, b0, ProverX64V3Clmul.Trace.add_ofInt_zero]
  · rw [hdi, b0]
    rfl
  · refine (hm.sameOutside_within hA.wf hw).mono fun a ⟨x, hx, b, sz, hb, h1, h2⟩ => ?_
    simp only [limRet, List.mem_singleton] at hx
    subst hx
    have hb1 : some (g 17, fsz + 8) = some (b, sz) := r0.symm.trans hb
    cases hb1
    rw [h17] at h1 h2
    exact inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2

omit [Host] in
/-- The words after the frame and the return address are the argument on the stack. -/
theorem stack_arg (r q : BitVec 64) (h1 : 632 ≤ (q - (r - 624#64)).toNat) (h2 : (q - (r - 624#64)).toNat < 640) :
    (q - (r + 8#64)).toNat < 8 := by
  bv_omega

/-- **A byte of the cuts' regions on the call's stack below the frame's words** is one of the return slot. -/
theorem Call.PassEnv.stack_low (H : c.PassEnv Stp it k S) {q : BitVec 64} (hq : InRegions c.regs q ∨ q = it)
    (h1 : scratchRet c.m0 c.S q) (h2 : q.toNat < c.fbase.toNat + 8) : InRange c.fbase 8 q := by
  have hp := H.pre
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, hntt, hrdx, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -, -, -, hSA, -⟩ := hp.pre
  have hl : c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables =
      (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) :: (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ::
        (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) :: (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++
          tableRegions transformTables)) := by
    simp only [TransformArgs.regions, List.cons_append, List.nil_append]
  have arg : ∀ r', r' ∈ (reg c.m0 .rdi, 48) :: (c.a.win, windowBytes) ::
      (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) :: (c.a.src, 32) :: ((c.a.msgPtr, 8 * c.a.msg.length) ::
        (nttRegions (reg c.m0 .rsi) ev tb c.a.N ++ tableRegions transformTables)) → InRange r'.1 r'.2 q → False :=
    fun r' hr' hx => (region_off hp hR (by rw [hl]; exact hr') hx).1 h1
  rcases hq with ⟨r, hr, hx⟩ | rfl
  · simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · have hx : (q - c.fbase).toNat < 640 := hx
      by_cases h632 : (q - c.fbase).toNat < 632
      · rw [NativeRustcX64.Sym.inRange_iff (by omega)]
        rw [BitVec.toNat_sub] at h632
        have := q.isLt
        omega
      · -- the argument on the stack is not of the call's stack
        refine absurd h1 (H.arg q ?_).2
        exact stack_arg (rspOf c.m0) q (Nat.le_of_not_lt h632) hx
    · refine (arg _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_).elim
      show InRange c.a.win windowBytes q
      rw [← hrdx]
      exact Nat.lt_of_lt_of_le hx (by decide : 33 ≤ windowBytes)
    · exact (arg (reg c.m0 .rsi, nttBytes) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (by simp [nttRegions]))))))) hx).elim
    · rw [hr8] at hx
      exact (arg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        hx).elim
    · exact (arg _ List.mem_cons_self hx).elim
    · exact ((hSA.2.2.2.1 q (.inl (.inr (.inl hx)))).1 h1).elim
  · exact (H.caller.itStack h1).elim

/-! ## The site -/

/-- **The closure's site at its entry**, for the claim of all tasks. -/
theorem Call.lone_srcSite (H : c.PassEnv Stp it k S) (hl : c.LayerOk s)
    (L : c.LateP it σ ls e.dmem) (hsp : rspOf e = c.fbase) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (hal : stream = true → c.a.w.toNat % 64 = 0 ∧ c.a.numNtts % 8 = 0)
    (hI : (c.wjob s inP ev tb stream).Inv e.dmem) : SrcSite (c.ldisp Stp s S σ ls e) (c.wjob s inP ev tb stream) 1824 := by
  have hp := H.pre
  have hS := H.stack
  have hin := H.inl
  have ht := H.tls
  have hs := H.pub
  have hroom : c.rt.budget + 640 ≤ S := Nat.le_trans (Nat.add_le_add_left (by decide) _) H.room
  have R0 := L.core.loneRoom hp hs hS hsp
  have hB2 : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have hnw : ∀ {o n : Nat}, o + n ≤ 632 → 0 < n → NoWrap (c.fr o) n := fun {o n} hon hn => by
    unfold NoWrap
    show (c.fbase + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    rw [po_add (by omega)]
    omega
  have hstk : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ LoneStk S e q := fun q hq hx => hq (hp.lone_stk hS hsp hx)
  have far : ∀ {q : BitVec 64}, c.FarOff it q → GotApart q 1 →
      ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → _ := fun {q} hF hg hP =>
    L.core.lone_byte (Stp := Stp) (job := c.winJob s) hp hs hS hsp (.inl (hstk q hF.stack)) hP hg
      (not_gone hF.own hF.some hF.scr) hF.scr hF.some
  have win : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → InRegions (c.inRs ev tb) q := fun q hq =>
    ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  obtain ⟨ev', tb', hN', -, -, hIn⟩ := hp.inputs hin
  obtain ⟨rfl, rfl⟩ := ntt_unique hN hN'
  have inp : ∀ {q : BitVec 64}, InRegions (c.inRs ev tb) q → _ := fun {q} hq => by
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hIn q hq
    exact L.core.lone_byte (Stp := Stp) (job := c.winJob s) hp hs hS hsp (.inl (hstk q h1)) (hp.input_pool hN hq).1 h3
      (not_gone h2 h7 h4) h4 h7
  have tls : ∀ q, TlsByte q → e.dmem.get? q = c.m0.dmem.get? q := fun q hq => L.same hp (ht.far hq)
  have site : Site (c.ldisp Stp s S σ ls e) (c.wjob s inP ev tb stream) := by
    refine ⟨R0.entryOk, runEntry_eq, rfl, hI, hnw (o := 216) (n := 32) (by decide) (by decide),
      hnw (o := 328) (n := 193) (by decide) (by decide), fun q hq => ?_, ⟨fun i hi => ?_, ht.index.2.1,
        ht.index.2.2.of_agree fun i hi => ?_⟩, ht.dtp, hl.gp_ok hp, hp.window_nw,
      fun q hq => ⟨Call.wwindow hp hin ht H.pass hN hq, ?_⟩, ht.cxa, by show c.rt.budget + 568 ≤ S; omega⟩
    · rcases hq with (hq | ⟨l, hl', hq⟩) | hq
      · rcases wreads_cases hp hN hq with ⟨hq, h88⟩ | ⟨hq, -⟩ | hq | hq
        · have hst := hp.fr_stk hq
          exact L.core.lone_byte hp hs hS hsp (.inr (by rw [hsp]; omega)) (fun hx => (hp.pool_off hx).1 hst)
            (hp.stk_got hst) (hp.stk_gone hs hst) (fun hx => hs.scr q hx hst) (hp.stk_some hst)
        · exact inp hq
        · exact far (H.pass.far hq) (H.pass.got q hq) (H.pass.pool q hq)
        · exact far (ht.far hq) (ht.got q hq) (ht.pool q hq)
      · have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
          simp only [GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl'
          rcases hl' with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
        exact R0.got_free hsym.1 hsym.2 hq
      · exact inp (win q hq)
    · show (e.dmem.get? _).isSome
      rw [tls _ (ProverAsm.Runtime.inRange_ofLt hi)]
      exact ht.index.1 i hi
    · exact tls _ (LocalJob.inRange_add (k := 8) (n := 16) (by omega) (show 16 ≤ 2 ^ 32 by decide))
    · obtain ⟨h1, -, h3, -⟩ := hIn q (win q hq)
      have hP := (hp.input_pool hN (win q hq)).1
      exact R0.unfixed (hstk q h1) (fun hx => hP (.inl (fixed_reads (c := c) (hx.imp_right .inl)))) h3
  obtain ⟨-, -, -, -, -, -, -, -, htab, -, _, _, -, -, -, -, hst1, hsN, h63, hrows, -, hdom, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hR, -⟩ := hp.pre
  have hheld : 0 < c.a.windowRows := by
    rcases hrows with e | ⟨e, -⟩ <;> rw [e] <;> exact Nat.two_pow_pos _
  have hg : (c.wjob s inP ev tb stream).gp.g ≤ 18 := Nat.le_trans (Nat.min_le_right _ _)
    (Nat.le_of_lt_succ (ProverAsm.Commit.X64.Keep.planFit_lt (by decide)))
  exact ⟨site, ⟨hroom, R0.got, hg, GJob.need_window SrcKind.Win.ne hg H.lanes⟩,
    ⟨hp.num_pos, fun e => (hal e).2, fun e => (hal e).1⟩, hheld, h63, Nat.lt_of_lt_of_le hst1 hsN, hdom,
    (hR.entry (r := (c.a.win, windowBytes)) (by simp [TransformArgs.regions])).1.1,
    hnw (o := 88) (n := 8) (by decide) (by decide),
    (hR.entry (r := (reg c.m0 .rsi, nttBytes)) (by simp [TransformArgs.regions, nttRegions])).1.1,
    fun t ht => ⟨(htab t ht).2.2.1, (htab t ht).1.2⟩, rfl, H.room,
      fun _ _ => rfl⟩

/-! ## The record after a claim -/

variable {job : Job} {W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {cl : Claim}

/-- **Where a claim that runs alone writes**: the window, the call's stack, a scratch, or what may be released. -/
theorem Call.LateP.lone_foot (L : c.LateP it σ ls e.dmem) (hp : Pre c) (hS : S + 1384 ≤ c.S) (hsp : rspOf e = c.fbase)
    (hcl : cl.worker = 0) (hW : ∀ q, W cl q → InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) {q : BitVec 64}
    (hq : LoneW (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e Stp) W cl e q) :
    InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ (scratchRet c.m0 c.S q ∧ q.toNat < c.fbase.toNat + 8) ∨
      InRegions (c.sc.regions c.T) q ∨ c.RtGone q := by
  obtain ⟨_, _, -, -, -, -, h0⟩ := hp.topo
  rcases hq with hx | hx | hx | hx | hx | ⟨i, hi, hx⟩
  · exact .inl (hW q hx)
  · exact .inr (.inl (hp.callee_stk (N := S) (by omega) hsp hx))
  · have hx : InRange (scratchCell (c.sc.tbs cl.worker) c.sc.off) scratchCellBytes q := hx
    rw [hcl] at hx
    exact .inr (.inr (.inl (cell_region h0 hx)))
  · exact .inr (.inr (.inr (L.core.own q hx)))
  · exact .inr (.inr (.inr (L.core.rt_gone q (.inr (.inl hx)))))
  · have hi : i < 1 := hi
    exact .inr (.inr (.inr (L.core.lines i (by omega) q hx)))

/-- A byte of the pool or of the workers' array is not written. -/
theorem Call.LateP.lone_pool (L : c.LateP it σ ls e.dmem) (hp : Pre c) (hin : c.InlShared it) (hS : S + 1384 ≤ c.S)
    (hsp : rspOf e = c.fbase) (h : LoneEnd (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e Stp) c.T W Q cl e st)
    (hcl : cl.worker = 0) (hW : ∀ q, W cl q → InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) {q : BitVec 64}
    (hq : PoolMem c.pool c.wp c.T c.m0.dmem q) : st.data.dmem.get? q = e.dmem.get? q := by
  obtain ⟨a1, a2, -, a4, -⟩ := hp.pool_off (.inl (.inl hq))
  refine h.same q fun hx => ?_
  rcases L.lone_foot hp hS hsp hcl hW hx with hx | hx | hx | hx
  · exact (hp.window_off hin hx).1 (.inl (.inl hq))
  · exact a1 hx.1
  · exact a4 hx
  · exact not_gone a2 (hp.reads_some (.inl hq)) a4 hx

/-- A worker's `WORKER_ID` is not written. -/
theorem Call.LateP.lone_id (L : c.LateP it σ ls e.dmem) (hp : Pre c) (hin : c.InlShared it) (hS : S + 1384 ≤ c.S)
    (hsp : rspOf e = c.fbase) (h : LoneEnd (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e Stp) c.T W Q cl e st)
    (hcl : cl.worker = 0) (hW : ∀ q, W cl q → InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) {q : BitVec 64}
    (hq : IdMem c.T c.sc.tbs q) : st.data.dmem.get? q = e.dmem.get? q := by
  have hP := c.idMem_poolBytes (d := c.m0.dmem) hq
  obtain ⟨a1, a2, -, a4, -⟩ := hp.pool_off hP
  refine h.same q fun hx => ?_
  rcases L.lone_foot hp hS hsp hcl hW hx with hx | hx | hx | hx
  · exact (hp.window_off hin hx).1 hP
  · exact a1 hx.1
  · exact a4 hx
  · exact not_gone a2 (hp.ids_off hq).2.2.1 a4 hx

/-- **The record after a claim that ran alone**, for a job that writes the window and keeps no block. -/
theorem Call.LateP.lone (L : c.LateP it σ ls e.dmem) (hp : Pre c) (hin : c.InlShared it) (hS : S + 1384 ≤ c.S)
    (hsp : rspOf e = c.fbase) (h : LoneEnd (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e Stp) c.T W Q cl e st)
    (hcl : cl.worker = 0) (hW : ∀ q, W cl q → InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q)
    (hQ : ∀ bs M, Q cl bs M → bs = []) : ∃ σ' ls', c.LateP it σ' ls' st.data.dmem := by
  obtain ⟨bs, σ', ls', hq, hstep, hnew, hhole, hkept⟩ := h.run
  obtain rfl := hQ bs _ hq
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hstep
  have rtm := L.core.rt_gone
  refine ⟨σ', ls', ⟨⟨r1, r2, fun p hx => rtm p (r5 p hx), fun i hi p hx => rtm p (r3 i hi p hx),
    ⟨r7.1.trans L.core.threads.1, r7.2.trans L.core.threads.2⟩,
    fun b hb hne => r4 b (L.core.live b hb hne) fun i hi => L.core.old_ne hp hb hne hi, fun b hb hnb p hx => ?_,
    fun p hg hm => hkept p (fun hx => hg (rtm p hx)) (L.core.kept p hg hm),
    fun p hp0 hu => hhole p hp0 (L.core.hole p hp0 hu), fun q hq => ?_, fun hT => ?_,
    L.core.ids.of_same (fun hT q hq => L.lone_pool hp hin hS hsp h hcl hW ⟨hT, .inr (.inl hq)⟩)
      fun q hq => L.lone_id hp hin hS hsp h hcl hW hq⟩, fun hT => ?_,
    newLive_trans L.new hnew⟩⟩
  · by_cases hl : b ∈ σ.live
    · exact L.core.fresh b hl hnb p hx
    · exact rtm p (r6 b hb hl p hx)
  · refine (h.same q fun hx => hq ?_).trans (L.core.mem q hq)
    rcases L.lone_foot hp hS hsp hcl hW hx with hx | hx | hx | hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx.1))
    · exact .inr (.inr (.inr (.inr (.inl hx))))
    · exact .inr (.inr (.inr (.inl hx)))
  · exact (L.core.woken hT).trans (Woken.of_kept fun q hq => L.lone_pool hp hin hS hsp h hcl hW ⟨hT, .inr (.inl hq)⟩)
  · exact (L.words hT).keep fun q hq => L.lone_pool hp hin hS hsp h hcl hW ⟨hT, .inl hq⟩

/-- **The bytes of the cuts' regions after a claim that ran alone**, but the call's return slot. -/
theorem Call.LateP.lone_regs (L : c.LateP it σ ls e.dmem) (H : c.PassEnv Stp it k S)
    (hsp : rspOf e = c.fbase) (h : LoneEnd (loneDisp c.rt S c.sc.tbs c.sc.off job c.cell σ ls e Stp) c.T W Q cl e st)
    (hcl : cl.worker = 0) (hW : ∀ q, W cl q → InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) {q : BitVec 64}
    (hq : InRegions c.regs q ∨ q = it) (hw : ¬ InRange c.fbase 8 q) : st.data.dmem.get? q = e.dmem.get? q := by
  have hp := H.pre
  have hS := H.stack
  obtain ⟨f1, f2, f3⟩ := hp.regs_free H.itOk H.inl H.pub H.caller hq
  have ho : ¬ c.σ.own q := by
    rcases hq with hq | rfl
    · exact (hp.regs_off H.arg H.pool hq).1
    · exact H.itOk.2.1
  refine h.same q fun hx => ?_
  rcases L.lone_foot hp hS hsp hcl hW hx with hx | hx | hx | hx
  · exact f1 hx
  · exact hw (H.stack_low hq hx.1 hx.2)
  · exact f2 hx
  · exact hp.regs_gone H.itOk H.inl H.pub H.caller ho hq hx

/-- **The inline call of a pass whose source is in the window** (728): a stop, or the end of the pass. -/
theorem Call.PassEnv.inlRuns (H : c.PassEnv Stp it k S) : c.InlRuns Stp k it := by
  intro s inP σ ls st hl h
  obtain ⟨⟨g, hA⟩, L, hrows⟩ := h
  have hp := H.pre
  have hin := H.inl
  have hN := hA.p.1
  obtain ⟨kg, hkg⟩ := H.run
  obtain ⟨kr, hkr⟩ := H.register
  obtain ⟨ka, hka⟩ := H.alloc
  obtain ⟨kf', hkf, hnull⟩ := H.finish
  obtain ⟨_, _, _, _, _, _, P⟩ := H.num
  have hS := H.stack
  obtain ⟨_, _, -, -, -, -, h0⟩ := hp.topo
  obtain ⟨ev, tb, stream, hntt, hal, hinv⟩ := Call.wInv hp hin H.pass rfl (by decide) hA hN L
  refine (Call.inl_enter H.code hA).bind fun ⟨e, pc⟩ ⟨hpc, hret, hsp, hdi, hsi, hdx, h12, hdf, hkept, hsame⟩ => ?_
  have hpc : pc = (c.winJob s).entry := hpc
  subst hpc
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have low : ∀ q, InRange c.fbase 8 q → scratchRet c.m0 c.S q := fun q hq =>
    hp.fr_stk (show InRange c.fbase 632 q from Nat.lt_of_lt_of_le hq (by decide))
  -- the return address is a write of `transform`
  have Le : c.LateP it σ ls e.dmem := L.write hp H.itOk hin H.pub H.caller H.callerPool hkept fun q hq =>
    hsame q fun hx => hq (.inl (Nat.lt_of_lt_of_le hx (by decide)))
  have R0 := Le.core.loneRoom hp H.pub hS hsp
  have winE : ∀ b < 8 * (c.a.windowRows * c.a.numNtts), e.dmem.get? (c.a.w + BitVec.ofNat 64 b) =
      st.data.dmem.get? (c.a.w + BitVec.ofNat 64 b) := fun b hb => hsame _ fun hx =>
    (hp.window_off hin (ProverAsm.Runtime.inRange_ofLt hb)).2 (low _ hx)
  obtain ⟨_, _, hntt', -, -, hIn⟩ := hp.inputs hin
  obtain ⟨rfl, rfl⟩ := ntt_unique hntt hntt'
  have invE : (c.wjob s inP ev tb stream).Inv e.dmem := by
    refine hinv.agree (fun q hq => hsame q fun hx => ?_) fun b hb => ?_
    · rcases wreads_cases hp hntt hq with ⟨-, h88⟩ | ⟨hq, -⟩ | hq | hq
      · have := (NativeRustcX64.Sym.inRange_iff (show c.fbase.toNat + 8 ≤ 2 ^ 64 by omega)).mp hx
        omega
      · exact (hIn q hq).1 (low q hx)
      · exact (H.pass.far hq).stack (low q hx)
      · exact (H.tls.far hq).stack (low q hx)
    · have hb : b < 8 * (c.a.windowRows * c.a.numNtts) := hb
      obtain ⟨-, h2, -, h4, -, -, h7⟩ := hIn (c.a.w + BitVec.ofNat 64 b)
        ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
          List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), ProverAsm.Runtime.inRange_ofLt hb⟩
      exact Le.core.kept _ (not_gone h2 h7 h4) h7
  have hsite := Call.lone_srcSite H hl Le hsp hntt hal invE
  have hpos : 0 < (c.winJob s).tasks := Nat.two_pow_pos _
  have hPR := Le.core.ready hp Le.words fun _ hq => hp.fixed_off H.offShared hin hq
  obtain ⟨hst, hal16⟩ := hp.callee_ok (N := S) (by omega) hsp fun q hq =>
    Le.core.kept q (hp.stk_gone H.pub hq) (hp.stk_some hq)
  have hpre : ClaimPre S (c.winJob s) c.cell (fun _ => True) (fun _ => False) (fun _ _ => True)
      ⟨0, (c.winJob s).tasks, 0⟩ e :=
    ⟨hdi, by rw [hsi]; rfl, by rw [hdx]; exact hN.count, hst, hal16, fun _ _ hx => hx, hPR.1.2.2.1, trivial, trivial,
      hdf.trans hN.df⟩
  refine (lone_win P H.lib hkg hkr hka hkf hnull (Nat.le_refl 1824)
    hsite hpos hpre h0 Le.core.scratch fun w hw _ q hq => ⟨fun hx => ?_,
    fun hx => ?_⟩).bind fun st1 h1 => ?_
  · exact (hIn q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
      List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hx⟩).2.2.2.1 (cell_region hw hq)
  · exact H.pub.scr q (cell_region hw hq) (hp.callee_stk (by omega) hsp hx).1
  rcases h1 with h1 | h1
  · exact .done _ (.inl h1)
  have hW : ∀ q, (c.wjob s inP ev tb stream).W ⟨0, (c.winJob s).tasks, 0⟩ q →
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
    rintro q ⟨b, hb, rfl, -⟩
    exact ProverAsm.Runtime.inRange_ofLt hb
  have hQ : ∀ bs M, (c.wjob s inP ev tb stream).Q e.dmem ⟨0, (c.winJob s).tasks, 0⟩ bs M → bs = [] := fun _ _ h => h.1
  obtain ⟨σ', ls', L1⟩ := Le.lone hp hin hS hsp h1 rfl hW hQ
  have rows1 : c.RowsAt (s + c.gAt s) st1.data.dmem := by
    obtain ⟨bs, _, _, hq, -⟩ := h1.run
    refine (hrows.keep hp winE).rows_of hp hl fun b hb => ?_
    have ht : (c.wjob s inP ev tb stream).task b < c.stepAt s := by
      rw [GJob.task_win]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have e2 := GJob.eff_win (y := c.wjob s inP ev tb stream) (d0 := e.dmem) (c := ⟨0, (c.winJob s).tasks, 0⟩)
      (hl.gp_ok hp) hp.window_nw hb (Nat.zero_le _) ht
    rw [Call.wjob_src] at e2
    exact (hq.2 _ ⟨b, hb, rfl, Nat.zero_le _, ht⟩).trans e2
  have own : ∀ q, InRegions c.regs q ∨ q = it → ¬ c.σ.own q := by
    rintro q (hq | rfl)
    · exact (hp.regs_off H.arg H.pool hq).1
    · exact H.itOk.2.1
  refine (ret_729 H.code (h1.pc.trans hret)).mono fun st2 ⟨p1, p2, p3, p4, p5⟩ => .inr ?_
  have hK : ∀ q, ¬ c.RtGone q → (st.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome := fun q hn hm => by
    rw [p5]
    obtain ⟨_, _, _, -, -, -, -, hk⟩ := h1.run
    exact hk q (fun hx => hn (Le.core.rt_gone q hx)) (hkept q hm)
  have hA' : At2 k c.m0 fsz c.Out (fun _ _ => False) (pCut 728 729 regs728) (c.WInl it s inP) g st
      (rtRel c.RtGone) := by
    rw [← c728_cut]
    exact hA
  refine ⟨⟨g, Call.at452_of hp hA' (fun _ hq => hq) hN.toWAt hN.layers p1 (p2.trans (h1.rsp.trans (by rw [hsp])))
    (p3.trans ((h1.regs .r12 rfl).trans h12)) (p4.trans h1.df) hK
    (fun q hq => hp.regs_gone H.itOk hin H.pub H.caller (own q hq) hq) fun q hq hw => ?_⟩, σ', ls',
    L1.write hp H.itOk hin H.pub H.caller H.callerPool (fun q hm => by rw [p5]; exact hm) fun q _ => p5 q,
    rows1.keep fun b _ => p5 _⟩
  have hw0 : ¬ InRange c.fbase 8 q := fun hx => hw ⟨(0, 8), List.mem_cons_of_mem _ List.mem_cons_self, by
    show InRange (c.fbase + 0#64) 8 q
    rw [BitVec.add_zero]
    exact hx⟩
  rw [p5, Le.lone_regs H hsp h1 rfl hW hq hw0]
  exact hsame q hw0

end

end

#guard_axioms ret_729
#guard_axioms Call.lone_srcSite
#guard_axioms Call.LateP.lone
#guard_axioms Call.LateP.lone_regs
#guard_axioms Call.PassEnv.inlRuns

end ProverX64V3Clmul.Ntt.Transform
