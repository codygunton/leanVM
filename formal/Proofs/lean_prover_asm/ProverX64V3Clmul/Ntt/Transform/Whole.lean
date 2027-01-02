module

public import ProverX64V3Clmul.Ntt.Transform.WholeParts
public import ProverX64V3Clmul.Ntt.Transform.WholeJoin
public import ProverX64V3Clmul.Ntt.Transform.SkSite
import ProverX64V3Clmul.Ntt.Transform.DpPost
import ProverX64V3Clmul.Ntt.Transform.DpPool
import ProverX64V3Clmul.Ntt.Transform.DpOpen
import ProverX64V3Clmul.Ntt.Transform.HaPost
import ProverX64V3Clmul.Ntt.Transform.HaJoin
import ProverX64V3Clmul.Ntt.Transform.HiEnd
import ProverX64V3Clmul.Ntt.Transform.Plan3
import ProverX64V3Clmul.Ntt.Transform.Transpose
import ProverX64V3Clmul.Ntt.Transform.Tls1
import ProverX64V3Clmul.Ntt.Transpose.ReserveCall
import ProverAsm.Heavy

/-!
# `transform`: the whole function

The parts of `transform`, one after the other, from its first directive to its return:

| step | from | to |
| --- | --- | --- |
| `Call.Parts.start` | the entry | the transpose (424 or 305), or the passes' call at 438 |
| `Call.Parts.mid` | there | the deep pass's dispatch (1021), or 1160 with every layer done |
| `Call.Parts.hand` | 1160 | the return |
| `Call.Parts.deep` | 1021 | the return |

`WholeParts` (`WholeParts.lean`) has the placed code, the contracts of the C library and of the pool, and the bounds
between the stacks.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Ntt.GatheredRun (NumPlaced)
open ProverX64V3Clmul.Ntt.Transpose (tlmStack TlmCalleesTo)
open ProverX64V3Clmul.Runtime.ReservePcsSeg (growCalls)
open ProverX64V3Clmul.Ntt.Replicate (FnSpec replStack)
open ProverX64V3Clmul.Ntt.ReplicateFn (fn_spec)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **After the setup**: the transpose's call on the caller's thread (424), its dispatch (305), or, with no transpose,
the passes' call of `__tls_get_addr` (438). -/
def Call.Started (c : Call) (k Sc : Nat) (it : BitVec 64) (st : MachineState) : Prop :=
  (∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g st (rtRel c.σ.own)) ∨
    (∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g st (rtRel c.σ.own)) ∨ ∃ g, c.AtTls k g st

end

end

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {c : Call} {it : BitVec 64} {Ss k Sc St Sg Sr : Nat}

omit [Host] in
/-- A zero byte as a word. -/
theorem byte_zero {d : DataMem} {a : BitVec 64} (h : d.get? a = some 0) : WordAt d a 1 0 :=
  wordAt_of_digits (by decide) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _, h]
    rfl

/-- **The transpose's callees on the caller's thread**, with the stops of a refused `posix_memalign` and of a
destructor's record that the C library has no memory for. -/
theorem Call.Parts.callees (H : c.Parts Ss k Sc St Sg Sr)
    (hgrow : ∃ kf, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf ∧
      ∀ st, ClaimStop (growCalls kf) st → Stp st) :
    TlmCalleesTo Stp c.rt (c.rt.budget + 128) (c.sc.tbs 0) 512 := by
  obtain ⟨kr, hkr⟩ := H.register
  obtain ⟨ka, hka⟩ := H.alloc
  obtain ⟨kf, hkf, hnull⟩ := hgrow
  obtain ⟨⟨hmc, -, hms, -⟩, hplt, htls, hcxa, hpma, -, -, hfree, -⟩ := H.lib
  have h1 : c.rt.budget ≤ c.rt.budget + 128 := Nat.le_add_right _ _
  exact ⟨hmc.up h1, hms.up h1, htls.up h1, hplt, fun σ m hm =>
    ProverX64V3Clmul.Runtime.Register.register_specR hkr (C := ProverAsm.Runtime.X64.Conf.all)
      (hcxa.up h1).toR (fun _ _ _ => .inl fun _ h => hnull _ (.inr ⟨h.1, h.2.2.1⟩)) σ m ⟨hm, .all⟩,
    ProverX64V3Clmul.Ntt.Transpose.ReserveCall.reserve_linesTo hka hkf hpma hmc hfree (Nat.le_refl _)
      (fun h => absurd h (by decide)) (fun _ h => hnull _ (.inl h)) (by decide)⟩

/-- What the transpose and the passes need. -/
theorem Call.Parts.env (H : c.Parts Ss k Sc St Sg Sr) (hst : TransformStops Stp StpS) (E : c.Entry it)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) : c.PassEnv Stp it k Sg where
  code := H.code
  run := H.run
  register := H.register
  alloc := H.alloc
  finish := hst.grow
  ok := hst.ok
  lanes := E.lanes
  num := H.numeric
  lib := H.lib
  pre := E.pre
  itOk := E.itOk
  addr := he
  clear := byte_zero E.clear
  inTask := E.inTaskTls
  arg := E.arg
  offShared := E.offShared
  pub := E.pub
  inl := E.inl
  tls := E.tls
  pass := E.pass
  caller := E.caller
  callerPool := E.callerPool
  msg _ := E.msgNe
  stack := H.claimStack
  room := H.room
  drain := H.drain

/-- **`IN_TASK`'s byte is `0` after the first call of `__tls_get_addr`.** -/
theorem Call.Entry.clear_after (E : c.Entry it) (hSc : Sc + 624 ≤ c.S) {d : DataMem}
    (hd : SameOutside c.m0.dmem d fun p => InRange (rspOf c.m0 - BitVec.ofNat 64 624) 624 p ∨ c.σ.own p ∨
      InRange (rspOf c.m0 - BitVec.ofNat 64 624 - BitVec.ofNat 64 Sc) Sc p ∨ Unm c.m0 p) : WordAt d it 1 0 :=
  byte_zero ((hd it fun hx => by
    rcases hx with hx | hx | hx | hx
    · exact E.caller.itStack (E.pre.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))
    · exact E.itOk.2.1 hx
    · exact E.caller.itStack (E.pre.on_stack hSc (.inr hx))
    · exact ProverAsm.Runtime.not_none_of_some E.itOk.2.2.1 hx).trans E.clear)

/-- **From the entry through the setup.** -/
theorem Call.Parts.start (H : c.Parts Ss k Sc St Sg Sr) (E : c.Entry it)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) :
    Eventually (step1 Host.exe) (c.Started k Sc it) ⟨c.m0, Host.addrOf k⟩ := by
  have hk := H.code
  have hp := E.pre
  refine (Pre.entry_step hk hp).bind fun s1 ⟨_, h1⟩ => (Pre.s66 hp hk h1).bind fun s2 ⟨_, h2⟩ =>
    (Pre.s106_196r hp hk h2).bind fun s3 h3 => ?_
  rcases h3 with ⟨_, h3⟩ | ⟨_, h3⟩
  · refine (Pre.s196 hp hk E.lanes h3).bind fun s4 ⟨_, h4⟩ => ?_
    refine (Call.tlsT_call hp hk h4 rfl rfl rfl rfl H.tlsStack H.tls H.plt E.arg fun _ hd =>
      (H.env (.atStop H.finish) E he).index hd).bind fun s5 h5 => ?_
    exact (Call.to_transpose hp hk E.itOk E.arg H.tlsStack he h5
      (E.clear_after H.tlsStack (h5.frame rfl rfl))).mono fun _ h => h.imp_right .inl
  · exact (Pre.s430 hp hk h3).mono fun _ h4 => .inr (.inr h4)

/-- **From the start of `transform` to 842**, where the gathered layers and the replication are done, or a stop. -/
theorem Call.Parts.mid842 (H : c.Parts Ss k Sc St Sg Sr) (hst : TransformStops Stp StpS) (E : c.Entry it)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) {s : MachineState} (h : c.Started k Sc it s) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ c.AtM k it c842 (fun _ => True) st) s := by
  obtain ⟨kt, hkt⟩ := H.tile
  obtain ⟨S1, hS, hF⟩ : ∃ S1, S1 + 624 ≤ c.S ∧ FnSpec c.rt S1 c.cell (c.sc.tbs 0) c.sc.off := by
    obtain ⟨_, h1⟩ := H.replicate
    obtain ⟨_, h2⟩ := H.replTask
    have h3 := H.replTls
    have h4 := H.replBound
    exact ⟨c.S - 624, by omega, fn_spec h1 h2 H.tls H.plt (by omega) H.memcpy H.replRoom
      H.drainRepl.claims.tasks (by omega)⟩
  refine ((H.env hst E he).transpose_land hkt (H.callees hst.grow) (by
    have h5 : tlmStack (c.rt.budget + 128) = ProverX64V3Clmul.Ntt.Transpose.tlmFrame + 56 + (c.rt.budget + 128) := rfl
    have h6 : ProverX64V3Clmul.Ntt.Transpose.tlmFrame = 176 := rfl
    have h7 := H.room
    have h8 := H.claimStack
    omega) H.tlsStack H.tls E.tp h).bind fun s1 h1 => ?_
  rcases h1 with h1 | h1 | ⟨hds, h1⟩
  · exact .done _ (.inl h1)
  · exact (Call.s820r E.pre H.code E.itOk E.inl E.pub E.caller E.callerPool
      (h1.atM E.pre E.itOk E.inl E.pub E.caller E.callerPool)).mono fun _ => .inr
  · exact (Call.s820t E.pre H.code E.itOk E.arg E.offShared E.pub E.inl E.caller E.callerPool E.mid hS hF he hds
      h1).bind fun _ h2 => (Call.s841 E.pre H.code E.itOk E.inl E.pub E.caller E.callerPool h2).mono fun _ => .inr

/-- **From the setup to the deep pass's dispatch, or to 1160**, or a stop. -/
theorem Call.Parts.mid (H : c.Parts Ss k Sc St Sg Sr) (hst : TransformStops Stp StpS) (E : c.Entry it)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) {s : MachineState} (h : c.Started k Sc it s) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ c.MidEnd k it st) s := by
  refine (H.mid842 hst E he h).bind fun s1 h1 => ?_
  rcases h1 with h1 | h1
  · exact .done _ (.inl h1)
  · exact (Call.s842_1021 E.pre H.code E.itOk E.arg E.offShared E.inl E.pub E.caller E.callerPool h1).mono fun _ => .inr

/-- **`hand_over`**, from 1160 with every layer done, to the return, or a stop. -/
theorem Call.Parts.hand {Bad : BitVec 64 → Prop} (H : c.Parts Ss k Sc St Sg Sr) (hs : TransformStops Stp StpS) (E : c.Entry it)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hBad : ∀ q, Bad q → InHole q) (hsink : ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS c.rt Ss c.a.sink c.j c.J c.H) (hst : c.j.Steps)
    (hC : c.j.Composes c.J c.H) (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) {s : MachineState} (h : c.AtM k it c1160m c.NoDeep s) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ c.Returned st) s := by
  have hk := H.code
  obtain ⟨kh, hkh⟩ := H.handOver
  have hv := E.vt _ handVt_mem
  have h1 := H.claimStack
  have h2 := H.sinkStack
  have hpc : s.pc = Host.addrOf (k + 1160) := by
    obtain ⟨_, _, _, hA, -⟩ := id h
    exact hA.pc
  obtain ⟨σ, ls, h⟩ := h.overAt E.pre
  refine (h.start hk E.pre hP E.itOk E.offShared E.pub E.inl E.caller E.callerPool E.inTaskTls E.sink hC H.tlsStack
    H.tls H.plt he hpc).bind fun s1 ⟨σ', hS, h1⟩ => ?_
  rcases h1 with ⟨hpc, -, hT⟩ | ⟨hpc, -⟩
  · exact (hS.at1246 E.pre hP E.offShared E.inl E.pub hv hT).returns hk hkh E.pre hP hBad E.itOk E.offShared E.pub hv
      E.inl E.caller E.callerPool E.sink (by have : drainFrame = 128 := rfl; omega)
      (by have := H.room; omega) (Nat.le_trans (Nat.add_le_add_left (by decide) _) H.sinkStack) H.drain hs.ok hs.sink hst hC hfr hpc
  · refine (hS.inlined hk E.pre hP E.pub E.inl E.sink (by omega) hsink hst hC hfr hpc).bind fun s2 h2 => ?_
    rcases h2 with h2 | ⟨hpc, hw, _, _, h2⟩
    · exact .done _ (.inl (hs.sink _ h2))
    · exact (h2.returns hk E.pre hP E.itOk E.offShared E.pub E.inl E.caller E.callerPool E.sink hC hw hpc).mono
        fun _ => .inr

/-- **The deep pass**, from its call of `__tls_get_addr` (1021), with its job in the frame, to the return, or a stop. -/
theorem Call.Parts.deep {Bad : BitVec 64 → Prop} (H : c.Parts Ss k Sc St Sg Sr) (hs : TransformStops Stp StpS) (E : c.Entry it)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hBad : ∀ q, Bad q → InHole q) (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) (hO : c.DeepOpen Stp k it) {s : MachineState}
    (h : c.AtM k it c1021 c.Deep s) (hE : c.DeepEnv s.data.dmem) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ c.Returned st) s := by
  have hk := H.code
  have h1 := H.claimStack
  have hv := E.vt _ deepVt_mem
  refine (h.deepSet hk E.pre hP E.itOk E.offShared E.pub E.inl E.caller E.callerPool E.inTaskTls E.sink hC H.tlsStack
    H.tls H.plt he hE).bind fun s1 ⟨σ, ls, hS, h1⟩ => ?_
  rcases h1 with ⟨hpc, -, hT⟩ | ⟨hpc, hn⟩
  · obtain ⟨_, hkc⟩ := H.deepTask
    obtain ⟨_, hka⟩ := H.alloc
    obtain ⟨_, hkf, hnull⟩ := hs.grow
    obtain ⟨_, hkr⟩ := H.register
    obtain ⟨_, _, _, _, _, _, hN⟩ := H.numeric
    have h2 := H.room
    have h3 : drainFrame = 128 := rfl
    exact hS.returns hk E.pre hP E.itOk E.offShared E.pub hv E.inl E.caller E.callerPool E.sink
        (by omega) (by omega) H.drain hs.ok hs.sink hst hC hfr hT
        (hS.tramp E.pre hP hBad E.offShared E.pub hv E.inl E.sink E.tls E.winNe hC hfr hkc hka hkf hkr
          hnull E.lanes (hN.wide (Nat.le_refl 1824)) (by omega) H.sinkStack (by omega) (by omega) hT) hpc
  · refine (hO.inline ls σ s1 hS hpc hn).bind fun s2 h2 => ?_
    rcases h2 with h2 | ⟨hpc, hbx, _, _, _, h2⟩
    · exact .done _ (.inl h2)
    · exact (h2.deepReturns hk E.pre hP E.itOk E.offShared E.pub E.inl E.caller E.callerPool E.sink hC hbx hpc).mono
        fun _ => .inr

/-- **`transform` returns its exact plan, or ends at a named stop**: `transform_onceTo` with the plan and the defer flag in
the result (`ExactPlanAt`). -/
theorem transform_exactTo {Bad : BitVec 64 → Prop} {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (hs : TransformStops Stp StpS) (hBad : ∀ q, Bad q → InHole q) (H : WholeParts rt S Ss cell tb off k Sc St Sg Sr) :
    ∀ σ T pool wp (sc : Scratches) a (j : SinkJob) J Hp, sc.tbs 0 = tb → sc.off = off →
      ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS rt Ss a.sink j J Hp →
      j.Steps → j.Composes J Hp → (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
      ProverAsm.Contract.Commit.Room.SpecVia Stp (Kraken.label! transformLabel)
        (TransformPreOnceTo StpS Bad Host.exe rt S Ss σ T pool wp cell sc a j J Hp)
        fun m m' => TransformPost rt S σ T pool wp cell sc a j Hp m m' ∧ HoleKept m m' ∧
          ExactPlanAt T a (reg m .rdi) m'.dmem := by
  intro σ T pool wp sc a j J Hp htb hoff hsink hst hC hfr m hP
  subst htb hoff
  obtain ⟨-, -, -, -, -, hD, -, hI, ⟨Ss', hpre⟩, -, hm⟩ := id hP
  let c : Call := ⟨rt, Host.exe, S, Ss', σ, T, pool, wp, cell, sc, a, j, J, Hp, m⟩
  have hfs : fsz ≤ S := Nat.le_trans (Nat.le_add_left _ _) H.tlsStack
  have E : c.Entry c.inTask := .of_clauses ⟨hpre, hfs, hm.argSource, hm.argResult⟩ hD hI hm
  have hH : c.Parts Ss k Sc St Sg Sr := H
  have run : Eventually (step1 Host.exe) (fun st => Stp st ∨ c.Returned st) ⟨c.m0, Host.addrOf k⟩ := by
    refine (hH.start E rfl).bind fun s1 h1 => (hH.mid hs E rfl h1).bind fun s2 h2 => ?_
    rcases h2 with h2 | h2 | ⟨h2, h3⟩
    · exact .done _ (.inl h2)
    · exact hH.hand hs E hP hBad hsink hst hC hfr rfl h2
    · exact hH.deep hs E hP hBad hst hC hfr rfl (hH.deepOpen E hP hs hsink hst hC hfr) h2 h3
  rw [show Kraken.label! transformLabel = Host.addrOf (k + 0) from H.code.label (j := 0) rfl]
  exact run.mono fun _ => Or.symm

/-- `transform_exactTo` with each stop entry as a stop. -/
theorem transform_exact {Bad : BitVec 64 → Prop} {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (hBad : ∀ q, Bad q → InHole q) (H : WholeParts rt S Ss cell tb off k Sc St Sg Sr) :
    ∀ σ T pool wp (sc : Scratches) a (j : SinkJob) J Hp, sc.tbs 0 = tb → sc.off = off → SinkSpec rt Ss a.sink j J Hp →
      j.Steps → j.Composes J Hp → (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
      SpecOrStop (Kraken.label! transformLabel) (TransformPreOnce Bad Host.exe rt S Ss σ T pool wp cell sc a j J Hp)
        fun m m' => TransformPost rt S σ T pool wp cell sc a j Hp m m' ∧ HoleKept m m' ∧
          ExactPlanAt T a (reg m .rdi) m'.dmem :=
  transform_exactTo (.atStop H.finish) hBad H

/-- **`transform` meets its contract with its stops named** (`TransformSpecOnceTo`), for a sink whose stops are `StpS`:
no panic of `transform` or of its jobs is a stop. `TransformStops.named` gives the stops of refused allocations. -/
theorem transform_onceTo {Bad : BitVec 64 → Prop} {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (hs : TransformStops Stp StpS) (hBad : ∀ q, Bad q → InHole q) (H : WholeParts rt S Ss cell tb off k Sc St Sg Sr) :
    TransformSpecOnceTo Stp StpS Bad rt S Ss cell tb off := fun σ T pool wp sc a j J Hp htb hoff hsink hst hC hfr m hP =>
  (transform_exactTo hs hBad H σ T pool wp sc a j J Hp htb hoff hsink hst hC hfr m hP).mono fun _ =>
    Or.imp_left fun ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩

/-- **`transform` meets its contract** (`TransformSpecOnce`) for a sink with a split initializer, from the placed code
and the contracts of its callees (`WholeParts`), for each set `Bad` of bytes in the hole that `transform`'s stack is
off. The run returns or ends at a stop entry. -/
theorem transform_once {Bad : BitVec 64 → Prop} {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (hBad : ∀ q, Bad q → InHole q) (H : WholeParts rt S Ss cell tb off k Sc St Sg Sr) :
    TransformSpecOnce Bad rt S Ss cell tb off :=
  transform_onceTo (.atStop H.finish) hBad H

end

end

#guard_axioms transform_exactTo
#guard_axioms transform_onceTo
#guard_axioms transform_exact
#guard_axioms transform_once

end ProverX64V3Clmul.Ntt.Transform
