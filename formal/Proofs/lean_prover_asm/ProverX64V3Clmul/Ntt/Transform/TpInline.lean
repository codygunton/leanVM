module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Ntt.Transform.TpSite
public import ProverX64V3Clmul.Ntt.Transpose.Spec
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.TpCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s transpose, the inline path: the closure's call from 424 to its return

With fewer than two tasks or one thread `transform` calls the transpose's task closure itself, for every tile, on its
own stack (directive 424). `Call.InlT.transposed` runs that call by the closure's contract (`Transpose.tlm_specTo`): a
stop, or directive 425 with every tile of the output made from the message at 424, the registers that the call keeps,
and the rest as `TlmPost` says.

- `Call.InlT.enter`: the call's one step, to the closure's entry.
- `Call.InlT.pre`: the closure's precondition (`TlmPre`) there.

**The premises on the caller's memory** are the pool path's, but those on the pool: `Call.OffShared`, `Call.PubShared`,
`Call.InlShared` and `Call.ScratchTls`. The last gives the `tls_index` clause.

**The stack bound** is the premise `hS`: `tlmStack S' + 624 ≤ c.S`, for `S'` bytes of stack for each of the closure's
callees. `transform`'s frame and its return address take `624`, and `tlmStack` adds the closure's own `232`.
The callees' contracts are `TlmCallees`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (tlmRegions tlmStack tlmLabel TlmPre TlmPost TlmCalleesTo)

set_option Elab.async false

@[expose] public section

sym_walk wInT := run AdditiveNttF64Transform.code jt [425] c424.i c424.S

section
variable [Kraken.Labels]

/-- The bytes that a run of the transpose may release to the system: the runtime's at the entry, those that were not
data memory, and the workers' old lines. -/
def Call.RtGone (c : Call) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ Unm c.m0 p ∨ ∃ i < c.T, InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 p

/-- **The bytes that the inline call may change**, the closure's stack `n` bytes: the return address, the output, the
stack below the frame, the dispatcher's scratch, the runtime's memory and what was not data memory. -/
def Call.InlW (c : Call) (n : Nat) (p : BitVec 64) : Prop :=
  InRange c.fbase 8 p ∨ InRange c.tcap.out (8 * c.tcap.outLen) p ∨ InRange (c.fbase - BitVec.ofNat 64 n) n p ∨
    InScratch (scratchCell (c.sc.tbs 0) c.sc.off) (c.sc.lines 0) p ∨ c.σ.own p ∨ Unm c.m0 p

end

/-- **After the inline call** (425), from the state `s` at 424, the runtime at `σ` at the closure's entry: every tile of
the output from the message at 424, the callee-saved registers as at 424, and what the closure's contract says from its
entry `e`, which differs from `s` in memory by the return address only. -/
structure Call.InlinedT [Host] (c : Call) (k S' : Nat) (σ : RtState) (s : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 425)
  rsp : rspOf st.data = c.fbase + 8#64
  saved : ∀ r ∈ Open.callee, reg st.data r = reg s r
  tiles : ∀ i < c.tcap.tiles, ∀ j < c.tcap.chunk,
    BytesAt st.data.dmem (c.tcap.outAddr i j) (c.tcap.tileBytes s.dmem i j)
  df : st.data.df = false
  kept : KeptOff c.RtGone s.dmem st.data.dmem
  same : SameOutside s.dmem st.data.dmem (c.InlW (tlmStack S'))
  threads : SameThreads c.σ σ
  owns : ∀ p, σ.own p → c.σ.own p ∨ Unm c.m0 p
  live : σ.live = c.σ.live
  call : ∃ e : MachineData, rspOf e = c.fbase ∧ Kept s.dmem e.dmem ∧ SameOutside s.dmem e.dmem (InRange c.fbase 8) ∧
    TlmPost c.rt S' σ c.T c.sc.tbs c.sc.off c.sc.lines c.tcap e st.data

end

public section

/-- The registers at the closure's entry, and the call's one write, its return address. -/
theorem wInT_regs : wInT.S0.reg .rsp = some (.ptr 0 0) ∧ wInT.S0.reg .rdi = some (.ptr 0 176) ∧
    wInT.S0.reg .rsi = some (.lit 0) ∧ wInT.S0.reg .rdx = some (.var 31) ∧ writesWithin wInT.S0 limRet = true := by
  decide +kernel

/-- The call keeps the callee-saved registers. -/
theorem wInT_saved : (Open.callee.all fun r => (c424.S.reg r).isSome && decide (wInT.S0.reg r = c424.S.reg r)) =
    true := by
  decide +kernel

section
variable [Host] {k : Nat} {c : Call} {Sc S' : Nat} {it : BitVec 64}

/-- **From directive 424 to the closure's entry**: the return address 425, RSP the frame's base, RDI the environment,
RSI `0`, RDX the task count, the callee-saved registers; memory changed in the return address only. -/
theorem Call.InlT.enter (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun e => e.pc = Kraken.label! tlmLabel ∧ retOf e.data = Host.addrOf (k + 425) ∧
      rspOf e.data = c.fbase ∧ reg e.data .rdi = c.fr 176 ∧ reg e.data .rsi = 0 ∧
      (reg e.data .rdx).toNat = c.tpTasks ∧ (∀ r ∈ Open.callee, reg e.data r = reg s.data r) ∧ e.data.df = false ∧
      Kept s.data.dmem e.data.dmem ∧ SameOutside s.data.dmem e.data.dmem (InRange c.fbase 8)) s := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have r0 : (c424.envAt k g s.data).regions[0]? = some (g 17, fsz + 8) :=
    regions_at (A := c424) (r := 0) (j := 17) (n := fsz + 8) rfl
  have b0 : (c424.envAt k g s.data).base 0 = c.fbase := (Env.base_eq r0).trans h17
  obtain ⟨w0, w1, w2, w3, hw⟩ := wInT_regs
  refine At2.walk (cuts := [425]) (jt := jt) hk hA wInT ⟨rfl, trivial⟩ ⟨fun e ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  have hsp : rspOf e.data = (c424.envAt k g s.data).base 0 + BitVec.ofInt 64 0 := hm.regs .rsp _ w0
  have hdi : reg e.data .rdi = (c424.envAt k g s.data).base 0 + BitVec.ofInt 64 176 := hm.regs .rdi _ w1
  have hsi : reg e.data .rsi = BitVec.ofNat 64 0 := hm.regs .rsi _ w2
  have hdx : reg e.data .rdx = g 31 := hm.regs .rdx _ w3
  refine ⟨hpc.1, hpc.2, ?_, ?_, hsi, by rw [hdx]; exact hA.p.1.tlm.tasks, fun r hr => ?_, hm.df.trans hA.p.1.mem.df,
    hm.kept_ro hA.wf, ?_⟩
  · rw [hsp, b0, ProverX64V3Clmul.Trace.add_ofInt_zero]
  · rw [hdi, b0]
    rfl
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp wInT_saved r hr)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
    have h2 : wInT.S0.reg r = c424.S.reg r := of_decide_eq_true h2
    exact (hm.regs r v (h2.trans hv)).trans (hA.m.regs r v hv).symm
  · refine (hm.sameOutside_within hA.wf hw).mono fun a ⟨x, hx, b, sz, hb, h1, h2⟩ => ?_
    simp only [limRet, List.mem_singleton] at hx
    subst hx
    have hb1 : some (g 17, fsz + 8) = some (b, sz) := r0.symm.trans hb
    cases hb1
    rw [h17] at h1 h2
    exact inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2

/-- The call's return address is in no byte that the closure reads. -/
theorem Call.tp_same (hp : Pre c) (hin : c.InlShared it) (ht : c.ScratchTls it) {d d' : DataMem}
    (hs : SameOutside d d' (InRange c.fbase 8)) {q : BitVec 64} (hq : c.tcap.ClaimR (c.fr 176) q) :
    d'.get? q = d.get? q := hs q fun hx => by
  have hst : scratchRet c.m0 c.S q := hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide))
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  rcases tp_reads hp hq with h | h | h
  · have h1 := h.2.1
    rw [NativeRustcX64.Sym.inRange_iff (show c.fbase.toNat + 8 ≤ 2 ^ 64 by omega)] at hx
    omega
  · obtain ⟨ev, tb, -, -, -, hI⟩ := hp.inputs hin
    exact (hI q ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩).1 hst
  · exact ht.stack q h hst

/-- **The closure's precondition at its entry** `e`, from the facts at 424. -/
theorem Call.InlT.pre (hp : Pre c) (hit : c.ItOk it) (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it)
    (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it) (hS : tlmStack S' + 624 ≤ c.S)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g s (rtRel c.σ.own)) {e : MachineData}
    (hsp : rspOf e = c.fbase) (hdi : reg e .rdi = c.fr 176) (hdx : (reg e .rdx).toNat = c.tpTasks)
    (hdf : e.df = false) (hk1 : Kept s.data.dmem e.dmem) (hs1 : SameOutside s.data.dmem e.dmem (InRange c.fbase 8)) :
    ∃ σ, SameThreads c.σ σ ∧ σ.live = c.σ.live ∧ (∀ p, σ.own p → c.σ.own p ∨ Unm c.m0 p) ∧
      TlmPre c.rt S' σ c.T c.sc.tbs c.sc.off c.sc.lines c.tcap e := by
  have hD : c.MemAt Sc it g e := hA.p.1.mem.step hp hit rfl rfl rfl hdf hk1
    (hs1.mono fun _ hq => .inl (Nat.lt_of_lt_of_le hq (by decide)))
  have hk0 : KeptOff c.σ.own c.m0.dmem e.dmem := fun p h1 h2 => hk1 p (hA.kept.getRt h1 h2)
  obtain ⟨hcg, -, σ, hat, hth, hlive, hown, htls⟩ := hD.scratches hp hSc hsh hk0
  have hJ := Call.InlT.job hp hA
  have hrl := hA.p.1.plan.noLanes
  obtain ⟨hNw, hAp⟩ := hJ.regions hp hrl hin ht
  obtain ⟨hst, -⟩ := hp.callee_ok hS hsp fun q hq => hk0 q (hp.pre.2.2.1.2.2.2.1 q hq) (hp.stk_some hq)
  have hT0 : 0 < c.T := by
    obtain ⟨_, _, -, -, -, -, hT⟩ := hp.topo
    exact hT
  have hstk : ∀ q, scratchRet e (tlmStack S') q → OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q := fun q hq =>
    stk_offRt hp hs hown (hp.callee_stk hS hsp hq).1
  -- the bytes that the closure uses
  have off : ∀ q, c.tcap.ClaimR (c.fr 176) q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      ¬ scratchRet e (tlmStack S') q ∧ OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q := by
    obtain ⟨ev, tb, -, -, -, hI⟩ := hp.inputs hin
    have inp : ∀ q, InRegions (c.inRs ev tb) q →
        ¬ scratchRet e (tlmStack S') q ∧ OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q := fun q hq => by
      obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hI q hq
      exact ⟨fun hx => h1 (hp.callee_stk hS hsp hx).1, offRt_of hown h2 h7 h3 h4⟩
    rintro q (hq | hq)
    · rcases tp_reads hp hq with hq | hq | hq
      · refine ⟨fun hx => ?_, stk_offRt hp hs hown (hp.fr_stk hq.1)⟩
        have h1 := (hp.callee_stk hS hsp hx).2
        have h2 := hq.2.1
        omega
      · exact inp q ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩
      · exact ⟨fun hx => ht.stack q hq (hp.callee_stk hS hsp hx).1,
          offRt_of hown (ht.own q hq) (BarFix.mapped ht.index.1 hq) (ht.got q hq) (ht.scr q hq)⟩
    · exact inp q ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
        List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  -- the `tls_index` is the entry's
  have tls : ∀ q, TlsByte q → e.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    hD.far_same hp hSc (ht.stack q hq) (ht.own q hq) (ht.src q hq) (ht.inTask q hq) (BarFix.mapped ht.index.1 hq)
  refine ⟨σ, hth, hlive, hown, by call_rule hdf, ⟨hst, hat.1, hat.2.1, fun q hq => (hstk q hq).1, hat.2.2, fun l hl i hi hq =>
    (hstk _ hq).2.1 l hl i hi (BarFix.self _)⟩, hT0, htls, ⟨?_, ?_, ?_, tlsOff_eq ht.dtp⟩, ?_, hJ.geometry, fun _ => ?_,
    fun i hi => hk1 _ (hJ.out i hi), fun i hi => hk1 _ (hJ.msg i hi), ?_, ?_, ?_,
    fun i hi p hq hx => (hstk p hx).2.2 i hi hq, fun p hq => ?_, ht.cxa, hJ.align⟩
  · rw [tlsIndex_eq]
    intro i hi
    have hb : TlsByte (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_ofLt hi
    rw [tls _ hb]
    exact ht.index.1 i hi
  · rw [tlsIndex_eq]
    exact ht.index.2.1
  · rw [tlsIndex_eq]
    exact ht.index.2.2.of_agree fun i hi =>
      tls _ (LocalJob.inRange_add (k := 8) (n := 16) (by omega) (show 16 ≤ 2 ^ 32 by decide))
  · rw [hdi]
    exact hJ.capture.move fun r hr q hq =>
      Call.tp_same hp hin ht hs1 ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hq⟩
  · show (reg e .rdx).toNat ≤ c.tcap.tiles
    rw [hdx, hJ.tiles]
  · show ∀ r ∈ tlmRegions c.tcap (reg e .rdi), NoWrap r.1 r.2
    rw [hdi]
    exact hNw
  · show ∀ r ∈ (tlmRegions c.tcap (reg e .rdi)).tail, Apart c.tcap.out (8 * c.tcap.outLen) r.1 r.2
    rw [hdi]
    exact hAp
  · show ∀ r ∈ tlmRegions c.tcap (reg e .rdi), ∀ p, InRange r.1 r.2 p → ¬ scratchRet e (tlmStack S') p ∧
      OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines p
    rw [hdi]
    intro r hr p hq
    rcases List.mem_cons.mp hr with rfl | hr
    · exact off p (.inr (Nat.lt_of_lt_of_le hq (Call.tcap_out_le hp hrl)))
    · exact off p (.inl ⟨r, hr, hq⟩)
  · -- the dispatcher's scratch is in no GOT slot
    rcases hq with hq | hq
    · exact fun l hl i hi hin => (hcg 0 hT0).1 l hl i hi (by rw [BarFix.one hin]; exact hq)
    · have hpos : 0 < (c.sc.lines 0).2 := Nat.pos_of_ne_zero fun h0 => by
        have h1 : (p - (c.sc.lines 0).1).toNat < lineBytes * (c.sc.lines 0).2 := hq
        rw [h0, Nat.mul_zero] at h1
        exact Nat.not_lt_zero _ h1
      have hg : GotApart (lineBlock (c.sc.lines 0)).1 (lineBlock (c.sc.lines 0)).2 :=
        hat.2.2.2.1 _ ((htls 0 hT0).2.1 hpos)
      exact fun l hl i hi hin => hg l hl i hi (by rw [BarFix.one hin]; exact hq)

/-- **`transform`'s transpose on the inline path**, from directive 424 to the closure's return (425), with the
stops of `do_reserve_and_handle`. -/
theorem Call.InlT.transposed {Stp : MachineState → Prop} {kt most : Nat} (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hc : TlmCalleesTo Stp c.rt S' (c.sc.tbs 0) most)
    (hmost : c.tcap.chunk < 2 ^ 64 → (c.tcap.chunk + 7) / 8 ≤ most) (hp : Pre c) (hit : c.ItOk it) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hS : tlmStack S' + 624 ≤ c.S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ ∃ σ, c.InlinedT k S' σ s.data st) s := by
  have hJ := Call.InlT.job hp hA
  refine (Call.InlT.enter hk hA).bind fun e ⟨hpc, hret, hsp, hdi, hsi, hdx, hsv, hdf, hk1, hs1⟩ => ?_
  obtain ⟨σ, hth, hlive, hown, hpre⟩ := Call.InlT.pre hp hit hSc hsh hs hin ht hS hA hsp hdi hdx hdf hk1 hs1
  have he : e = ⟨e.data, Kraken.label! tlmLabel⟩ := by rw [← hpc]
  have hchunk : c.tcap.chunk < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, hcap, -⟩ := id hpre
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hcap
    exact h
  have run := ProverX64V3Clmul.Ntt.Transpose.tlm_specTo hkt hc (off := c.sc.off) σ c.T c.sc.tbs c.sc.lines c.tcap rfl
    (hmost hchunk) e.data hpre
  rw [← he] at run
  refine run.mono fun st h => ?_
  rcases h with ⟨h1, h2, h3⟩ | h
  · obtain ⟨t1, t2, -, ⟨t4, t5⟩, t6, -⟩ := id h3
    -- what was data memory at the entry and is not the runtime's is so at the call
    have there : ∀ p, ¬ c.σ.own p → ¬ Unm c.m0 p → (e.data.dmem.get? p).isSome := fun p h1 h2 =>
      hk1 p (hA.kept.getRt h1 (by
        unfold Unm at h2
        cases hm : c.m0.dmem.get? p with
        | none => exact absurd (by rw [hm]; rfl) h2
        | some v => rfl))
    have hhi : (reg e.data .rdx).toNat = c.tcap.tiles := hdx.trans hJ.tiles.symm
    refine .inr ⟨σ, h1.trans hret, by rw [h2, hsp], fun r hr => ?_, fun i hi j hj => ?_, t6.trans hdf,
      fun p hg hm => t5 p (fun hx => ?_) (hk1 p hm), (hs1.trans t2).mono fun p hx => ?_, hth, hown, hlive,
      e.data, hsp, hk1, hs1, h3⟩
    · exact (t4 r ((show ∀ r ∈ Open.callee, calleeSaved r = true by decide) r hr)).trans (hsv r hr)
    · have hb := t1 i (by show (reg e.data .rsi).toNat ≤ i; rw [hsi]; exact Nat.zero_le _)
        (by show i < (reg e.data .rdx).toNat; rw [hdx, ← hJ.tiles]; exact hi) j hj
      rw [ProverX64V3Clmul.Ntt.Transpose.tile_same (d := s.data.dmem) hJ.geometry (fun q hq =>
        Call.tp_same hp hin ht hs1 ⟨(c.tcap.msg, 8 * c.tcap.msgLen), List.mem_cons_self, hq⟩) hi hj] at hb
      exact hb
    · -- what the closure may release
      rcases hx with hx | hx | hx
      · exact hg ((hown p hx).imp_right .inl)
      · exact ProverAsm.Runtime.not_none_of_some (hk1 p hm) hx
      · exact hg (.inr (.inr hx))
    · -- what the call changes
      rcases hx with hx | ⟨t, -, ht2, hx⟩ | hx | hx | hx | hx
      · exact .inl hx
      · have ht3 : t < c.tcap.tiles := by
          rw [← hhi]
          exact ht2
        exact .inr (.inl (ProverX64V3Clmul.Ntt.Transpose.TCapture.claim_out (T := 1) (c := ⟨0, c.tcap.tiles, 0⟩)
          hJ.geometry hJ.outWrap ⟨Nat.lt_of_le_of_lt (Nat.zero_le t) ht3, Nat.le_refl _, Nat.one_pos⟩
          ⟨t, Nat.zero_le t, ht3, hx⟩))
      · have hx : InRange (rspOf e.data - BitVec.ofNat 64 (tlmStack S')) (tlmStack S') p := hx
        rw [hsp] at hx
        exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr (.inl hx)))
      · exact .inr (.inr (.inr (.inr (hown p hx))))
      · refine .inr (.inr (.inr (.inr ?_)))
        by_cases ho : c.σ.own p
        · exact .inl ho
        · exact .inr (Classical.byContradiction fun hu => ProverAsm.Runtime.not_none_of_some (there p ho hu) hx)
  · exact .inl h

end

end

#guard_axioms Call.InlT.pre
#guard_axioms Call.InlT.transposed

end ProverX64V3Clmul.Ntt.Transform
