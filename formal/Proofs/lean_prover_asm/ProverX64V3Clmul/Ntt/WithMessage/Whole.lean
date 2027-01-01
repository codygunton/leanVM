module

public import ProverX64V3Clmul.Ntt.WithMessage.Lone
public import ProverX64V3Clmul.Ntt.Transform.WholeParts
public import ProverX64V3Clmul.Ntt.GatheredRun.Closed
import ProverAsm.Heavy

/-!
# `DeepPass::with_message` meets its contract

`with_message_spec`: the pinned code of `with_message`, called with no output buffer on a message in row order, returns
with `WithMessagePost`: the sink was called once on each block of finished rows. Or it is at one of the named stops: a
refused `posix_memalign` in a claim, or a stop of the sink's own.

`WithMessageParts` has the premises: the code's places, the contracts of the C library, the pool's contract (`drain`),
and the bytes of stack. `TransformStops` says which stops are named.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.Transform (TransformStops)

set_option Elab.async false

@[expose] public section

/-- **What the call of `with_message` needs of the program and of its callees**, for `S` bytes of stack, `Sd` of them for
a claim of the dispatch and `Ss` for a call of the sink. -/
structure WithMessageParts [Host] (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off Sd : Nat) : Prop where
  code : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.DeepPassWithMessage.code k
  closure : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.WithMessageClosure1.code k
  reserve : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k
  register : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code k
  numeric : ∃ kf kl k0 k1 k2 kt, ProverX64V3Clmul.Ntt.GatheredRun.NumPlaced kf kl k0 k1 k2 kt
  lib : LoneLib rt tb
  drain : DrainSpecMachine rt Sd cell off
  claimStack : Sd + 1048 ≤ S
  sinkStack : Ss + 240 ≤ Sd
  room : rt.budget + 2112 ≤ Sd

end

public section

theorem label_0 : ProverX64V3Clmul.Ntt.DeepPassWithMessage.code[0]? = some (.label withMessageLabel) := by decide +kernel

/-- **`DeepPass::with_message` meets its contract.** -/
theorem with_message_spec [Host] {Stp StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {rt : Runtime} {S Ss Sd : Nat}
    {cell tb : BitVec 64} {off : Nat} (hs : TransformStops Stp StpS) (hBad : ∀ q, Bad q → InHole q)
    (H : WithMessageParts rt S Ss cell tb off Sd) : WithMessageSpecTo Stp StpS Bad rt S Ss cell tb off := by
  intro σ T pool wp sc a ev tb' j J Hp htb hoff hsink hst hC m p
  subst htb hoff
  let c : WCall := ⟨rt, S, Ss, σ, T, pool, wp, cell, sc, a, ev, tb', j, J, Hp, m⟩
  have p : c.Pre StpS Bad Host.exe := p
  obtain ⟨k, hk⟩ := H.code
  obtain ⟨kc, hkc⟩ := H.closure
  obtain ⟨ka, hka⟩ := H.reserve
  obtain ⟨kr, hkr⟩ := H.register
  obtain ⟨_, _, _, _, _, _, hN⟩ := H.numeric
  obtain ⟨kf, hkf, hnull⟩ := hs.grow
  have hL := hN.wide (Nat.le_refl 1824)
  have s1 := H.claimStack
  have s2 := H.sinkStack
  have s3 := H.room
  have hS : 296 ≤ c.S := show 296 ≤ S by omega
  have hdf : drainFrame ≤ 700 := by decide
  have run : Eventually (step1 Host.exe) (fun st => Stp st ∨ st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      WithMessagePost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data ∧ HoleKept c.m0 st.data)
      ⟨c.m0, Host.addrOf k⟩ := by
    refine (to_head p hk hS (show rt.budget + 288 ≤ S by omega) H.lib.tls H.lib.plt).bind fun sh ⟨σ', h⟩ => ?_
    refine (head_ends head hk (h.headK p hS)).bind fun st hst' => ?_
    have mid : Eventually (step1 Host.exe) (fun st' => Stp st' ∨ At188 c k st') st := by
      rcases hst' with ⟨hi, -⟩ | hp
      · exact lone_run p hk (show Sd + 1048 ≤ S from s1) hC hst hsink hkc hka hkf hkr hnull hs.sink H.lib hL s2
          (show rt.budget + 368 ≤ Sd by omega) (show rt.budget + 1824 + 288 ≤ Sd by omega) h hi
      · exact pool_run p hk hS (show Sd + drainFrame + 296 ≤ S by omega) hC hst hBad hkc hka hkf hkr hnull hs.ok hs.sink H.drain hL s2
          (show rt.budget + 368 ≤ Sd by omega) (show rt.budget + 1824 + 288 ≤ Sd by omega) h hp
    exact mid.bind fun s hs => hs.elim (fun hs => .done _ (.inl hs)) fun hs => (leave p hk hS hC hs).mono fun _ h => .inr h
  rw [show Kraken.label! withMessageLabel = Host.addrOf (k + 0) from hk.label (j := 0) label_0]
  exact run.mono fun st h => h.symm.imp_left fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩

end

#guard_axioms with_message_spec

end ProverX64V3Clmul.Ntt.WithMessage
