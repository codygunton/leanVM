module

public import ProverX64V3Clmul.Ntt.Transform.WholePre
public import ProverX64V3Clmul.Ntt.Transform.WholeJoin
public import ProverX64V3Clmul.Ntt.Transform.WpLand
public import ProverX64V3Clmul.Ntt.Transform.DpStart
public import ProverX64V3Clmul.Ntt.Transform.DpSite
public import ProverX64V3Clmul.Ntt.Transform.SkSite
import ProverX64V3Clmul.Ntt.Transform.DpPost
import ProverX64V3Clmul.Ntt.Transform.HaPost
import ProverX64V3Clmul.Ntt.Transform.HaJoin
import ProverX64V3Clmul.Ntt.Transform.HiEnd
import ProverX64V3Clmul.Ntt.Transform.Plan3
import ProverX64V3Clmul.Ntt.Transform.Transpose
import ProverX64V3Clmul.Ntt.Transform.Tls1
public import ProverX64V3Clmul.Ntt.Replicate.FnProof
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

`WholeParts` has the placed code, the contracts of the C library and of the pool, and the bounds between the stacks.

**One part is open here**, `Call.DeepOpen`: the deep pass's task closure, as the claims of its dispatch and as a call on
the caller's thread.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Ntt.GatheredRun (NumPlaced)
open ProverX64V3Clmul.Ntt.Transpose (tlmStack TlmCallees)
open ProverX64V3Clmul.Ntt.Replicate (FnSpec replStack)
open ProverX64V3Clmul.Ntt.ReplicateFn (fn_spec)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **What `transform`'s run takes besides its precondition**, its code at `k`, for a runtime `rt`, `S` bytes of stack,
and the sink's calls with `Ss`: `__tls_get_addr` runs with `Sc` bytes, the transpose's callees with `St`, a claim with
`Sg`, and `memcpy` with `Sr` in the task closure of `source::replicate`. -/
structure WholeParts (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off k Sc St Sg Sr : Nat) : Prop where
  code : NativeRustcX64.Placed AdditiveNttF64Transform.code k
  tile : ∃ kt, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt
  run : ∃ kg, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg
  handOver : ∃ kh, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code kh
  replicate : ∃ kr, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.SourceReplicate.code kr
  replTask : ∃ kt, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code kt
  register : ∃ kr, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  alloc : ∃ ka, NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  finish : ∃ kf, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf
  numeric : ∃ ks kl k0 k1 k2 kt, NumPlaced ks kl k0 k1 k2 kt
  tls : TlsGetAddrSpec rt Sc tb
  plt : PltJmp "__tls_get_addr"
  tlm : TlmCallees rt St tb
  lib : LoneLib rt tb
  drain : DrainSpecMachine rt Sg cell off
  drainRepl : DrainSpecMachine rt (replStack Sr) cell off
  memcpy : MemcpySpec Sr
  tlsStack : Sc + 624 ≤ S
  tlmStack : tlmStack St + 624 ≤ S
  claimStack : Sg + 1384 ≤ S
  replRoom : rt.budget ≤ Sr
  replTls : Sc + 176 + 624 ≤ S
  replBound : replStack Sr + drainFrame + 176 + 624 ≤ S
  sinkStack : Ss + 32 ≤ Sg
  room : rt.budget + 2384 ≤ Sg

/-- `WholeParts` for the call `c`. -/
abbrev Call.Parts (c : Call) (Ss k Sc St Sg Sr : Nat) : Prop :=
  WholeParts c.rt c.S Ss c.cell (c.sc.tbs 0) c.sc.off k Sc St Sg Sr

/-- **At `transform`'s return**, with its postcondition. -/
def Call.Returned (c : Call) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data

/-- **What is open of the deep pass**, the claims' stack `S` bytes, the sink's `Ss`:

- `dispatch`: at the dispatch (1036) the trampoline of `DeepPass::in_place`'s closure meets the pool's contract;
- `inline`: the closure's call on the caller's thread (1149) ends at 1156, after the sink's last call, or at a stop. -/
structure Call.DeepOpen (c : Call) (k S Ss : Nat) (it : BitVec 64) (Bad : BitVec 64 → Prop) : Prop where
  dispatch : ∀ ls σ (s : MachineState), c.DeepSet it ls σ s.data → s.pc = Host.addrOf (k + 1036) →
    2 ≤ c.a.windowRows / 2 ^ c.a.blockLog c.T → 2 ≤ c.T → c.TrampAt deepSite it k S Ss ls σ s.data.dmem Bad
  inline : ∀ ls σ (s : MachineState), c.DeepSet it ls σ s.data → s.pc = Host.addrOf (k + 1149) →
    (c.a.windowRows / 2 ^ c.a.blockLog c.T < 2 ∨ c.T = 1) → Eventually (step1 Host.exe) (fun st => AtStop st ∨
      st.pc = Host.addrOf (k + 1156) ∧ reg st.data .rbx = it ∧ ∃ bs ls' σ', c.EndAt it true bs ls' σ' st.data) s

/-- **After the setup**: the transpose's call on the caller's thread (424), its dispatch (305), or, with no transpose,
the passes' call of `__tls_get_addr` (438). -/
def Call.Started (c : Call) (k Sc : Nat) (it : BitVec 64) (st : MachineState) : Prop :=
  (∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g st (rtRel c.σ.own)) ∨
    (∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g st (rtRel c.σ.own)) ∨ ∃ g, c.AtTls k g st

end

end

public section

section
variable [Host] {c : Call} {it : BitVec 64} {Ss k Sc St Sg Sr : Nat}

omit [Host] in
/-- A zero byte as a word. -/
theorem byte_zero {d : DataMem} {a : BitVec 64} (h : d.get? a = some 0) : WordAt d a 1 0 :=
  wordAt_of_digits (by decide) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _, h]
    rfl

/-- What the transpose and the passes need. -/
theorem Call.Parts.env (H : c.Parts Ss k Sc St Sg Sr) (E : c.Entry it)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) : c.PassEnv it k Sg where
  code := H.code
  run := H.run
  register := H.register
  alloc := H.alloc
  finish := H.finish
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
      (H.env E he).index hd).bind fun s5 h5 => ?_
    exact (Call.to_transpose hp hk E.itOk E.arg H.tlsStack he h5
      (E.clear_after H.tlsStack (h5.frame rfl rfl))).mono fun _ h => h.imp_right .inl
  · exact (Pre.s430 hp hk h3).mono fun _ h4 => .inr (.inr h4)

/-- **From the setup to the deep pass's dispatch, or to 1160**, or a stop. -/
theorem Call.Parts.mid (H : c.Parts Ss k Sc St Sg Sr) (E : c.Entry it)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) {s : MachineState} (h : c.Started k Sc it s) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ c.MidEnd k it st) s := by
  obtain ⟨kt, hkt⟩ := H.tile
  obtain ⟨S1, hS, hF⟩ : ∃ S1, S1 + 624 ≤ c.S ∧ FnSpec c.rt S1 c.cell (c.sc.tbs 0) c.sc.off := by
    obtain ⟨_, h1⟩ := H.replicate
    obtain ⟨_, h2⟩ := H.replTask
    have h3 := H.replTls
    have h4 := H.replBound
    exact ⟨c.S - 624, by omega, fn_spec h1 h2 H.tls H.plt (by omega) H.memcpy H.replRoom H.drainRepl (by omega)⟩
  refine ((H.env E he).transpose_land hkt H.tlm H.tlmStack H.tlsStack H.tls E.tp h).bind fun s1 h1 => ?_
  rcases h1 with h1 | h1 | ⟨hds, h1⟩
  · exact .done _ (.inl h1)
  · exact (Call.s820r_1021 E.pre H.code E.itOk E.arg E.offShared E.inl E.pub E.caller E.callerPool
      (h1.atM E.pre E.itOk E.inl E.pub E.caller E.callerPool)).mono fun _ => .inr
  · exact (Call.s820_1021 E.pre H.code E.itOk E.arg E.offShared E.inl E.pub E.caller E.callerPool E.mid hS hF he hds
      h1).mono fun _ => Or.symm

/-- **`hand_over`**, from 1160 with every layer done, to the return, or a stop. -/
theorem Call.Parts.hand {Bad : BitVec 64 → Prop} (H : c.Parts Ss k Sc St Sg Sr) (E : c.Entry it)
    (hP : TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hBad : ∀ q, Bad q → InHole q) (hsink : SinkSpec c.rt Ss c.a.sink c.j c.J c.H) (hst : c.j.Steps)
    (hC : c.j.Composes c.J c.H) (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) {s : MachineState} (h : c.AtM k it c1160m c.NoDeep s) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ c.Returned st) s := by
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
      (by have := H.room; omega) H.sinkStack H.drain hst hC hfr hpc
  · refine (hS.inlined hk E.pre hP E.pub E.inl E.sink (by omega) hsink hst hC hfr hpc).bind fun s2 h2 => ?_
    rcases h2 with h2 | ⟨hpc, hw, _, _, h2⟩
    · exact .done _ (.inl h2)
    · exact (h2.returns hk E.pre hP E.itOk E.offShared E.pub E.inl E.caller E.callerPool E.sink hC hw hpc).mono
        fun _ => .inr

/-- **The deep pass**, from its call of `__tls_get_addr` (1021), with its job in the frame, to the return, or a stop. -/
theorem Call.Parts.deep {Bad : BitVec 64 → Prop} (H : c.Parts Ss k Sc St Sg Sr) (E : c.Entry it)
    (hP : TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hst : c.j.Steps) (hC : c.j.Composes c.J c.H)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) (hO : c.DeepOpen k Sg Ss it Bad) {s : MachineState}
    (h : c.AtM k it c1021 c.Deep s) (hE : c.DeepEnv s.data.dmem) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ c.Returned st) s := by
  have hk := H.code
  have h1 := H.claimStack
  have hv := E.vt _ deepVt_mem
  refine (h.deepSet hk E.pre hP E.itOk E.offShared E.pub E.inl E.caller E.callerPool E.inTaskTls E.sink hC H.tlsStack
    H.tls H.plt he hE).bind fun s1 ⟨σ, ls, hS, h1⟩ => ?_
  rcases h1 with ⟨hpc, hn, hT⟩ | ⟨hpc, hn⟩
  · exact hS.returns hk E.pre hP E.itOk E.offShared E.pub hv E.inl E.caller E.callerPool E.sink
      (by have : drainFrame = 128 := rfl; omega) (by have := H.room; omega) H.drain hst hC hfr hT
      (hO.dispatch ls σ s1 hS hpc hn hT) hpc
  · refine (hO.inline ls σ s1 hS hpc hn).bind fun s2 h2 => ?_
    rcases h2 with h2 | ⟨hpc, hbx, _, _, _, h2⟩
    · exact .done _ (.inl h2)
    · exact (h2.deepReturns hk E.pre hP E.itOk E.offShared E.pub E.inl E.caller E.callerPool E.sink hC hbx hpc).mono
        fun _ => .inr

/-- **`transform` meets its contract** for a sink with a split initializer, given the task closure of
its deep pass (`hdeep`). -/
theorem transform_once {Bad : BitVec 64 → Prop} {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (hBad : ∀ q, Bad q → InHole q) (H : WholeParts rt S Ss cell tb off k Sc St Sg Sr)
    (hdeep : ∀ c : Call, c.exe = Host.exe → c.rt = rt → c.S = S → c.cell = cell → c.sc.tbs 0 = tb → c.sc.off = off →
      c.Entry c.inTask →
      TransformPreOnce Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0 →
      SinkSpec c.rt Ss c.a.sink c.j c.J c.H → c.j.Steps → c.j.Composes c.J c.H →
      (∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) → c.DeepOpen k Sg Ss c.inTask Bad) :
    TransformSpecOnce Bad rt S Ss cell tb off := by
  intro σ T pool wp sc a j J Hp htb hoff hsink hst hC hfr m hP
  subst htb hoff
  obtain ⟨-, -, -, -, -, hD, -, hI, ⟨Ss', hpre⟩, -, hm⟩ := id hP
  let c : Call := ⟨rt, Host.exe, S, Ss', σ, T, pool, wp, cell, sc, a, j, J, Hp, m⟩
  have hfs : fsz ≤ S := Nat.le_trans (Nat.le_add_left _ _) H.tlsStack
  have E : c.Entry c.inTask := .of_clauses ⟨hpre, hfs, hm.argSource, hm.argResult⟩ hD hI hm
  have hH : c.Parts Ss k Sc St Sg Sr := H
  have run : Eventually (step1 Host.exe) (fun st => AtStop st ∨ c.Returned st) ⟨c.m0, Host.addrOf k⟩ := by
    refine (hH.start E rfl).bind fun s1 h1 => (hH.mid E rfl h1).bind fun s2 h2 => ?_
    rcases h2 with h2 | h2 | ⟨h2, h3⟩
    · exact .done _ (.inl h2)
    · exact hH.hand E hP hBad hsink hst hC hfr rfl h2
    · exact hH.deep E hP hst hC hfr rfl (hdeep c rfl rfl rfl rfl rfl rfl E hP hsink hst hC hfr) h2 h3
  rw [show Kraken.label! transformLabel = Host.addrOf (k + 0) from H.code.label (j := 0) rfl]
  exact run.mono fun _ => Or.symm

end

end

#guard_axioms transform_once

end ProverX64V3Clmul.Ntt.Transform
