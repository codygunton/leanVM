module

public import ProverX64V3Clmul.Ntt.Transform.Whole
public import ProverX64V3Clmul.Ntt.Transform.MdRows
import ProverX64V3Clmul.Ntt.Transpose.ReserveCall
import ProverAsm.Runtime.X64.Budget
import ProverAsm.Heavy

/-!
# `transform`: from the entry to the first data in the window

`Call.Parts.firstData` runs `transform` from its entry to the gathered passes' call of `__tls_get_addr`, for a plan that
reads the lanes, or to the end of the transpose, with the window's first rows. Its only stop is that of a
refused `posix_memalign` in the transpose's task, on the caller's thread or on the pool (`ClaimNull (growCalls kf)`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (tlmStack TlmCalleesTo)
open ProverX64V3Clmul.Runtime.ReservePcsSeg (growCalls)

set_option Elab.async false

public section

section
variable [Host] {c : Call} {it : BitVec 64} {Ss k Sc St Sg Sr : Nat}

/-- The transpose's tile takes at most 512 lines of the scratch. -/
theorem Call.Entry.tile_lines (E : c.Entry it) : c.tcap.need ≤ 512 := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, hnl0, -⟩ := E.pre.args
  exact Call.tcap_need (Nat.lt_of_lt_of_le hnl0 E.pre.lanes_le) E.lanes

/-- **The transpose's callees on the caller's thread**, with the stop of a refused `posix_memalign`. -/
theorem Call.Parts.callees (H : c.Parts Ss k Sc St Sg Sr) :
    ∃ kf, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf ∧
      TlmCalleesTo (ClaimNull (growCalls kf)) c.rt (c.rt.budget + 128) (c.sc.tbs 0) 512 := by
  obtain ⟨kr, hkr⟩ := H.register
  obtain ⟨ka, hka⟩ := H.alloc
  obtain ⟨kf, hkf⟩ := H.finish
  obtain ⟨⟨hmc, -, hms, -⟩, hplt, htls, hcxa, hpma, -, -, hfree, -⟩ := H.lib
  have h1 : c.rt.budget ≤ c.rt.budget + 128 := Nat.le_add_right _ _
  exact ⟨kf, hkf, hmc.up h1, hms.up h1, htls.up h1, hplt, fun σ m hm =>
    ProverX64V3Clmul.Runtime.Register.register_specR hkr (C := ProverAsm.Runtime.X64.Conf.all)
      (hcxa.up h1).toR σ m ⟨hm, .all⟩,
    ProverX64V3Clmul.Ntt.Transpose.ReserveCall.reserve_linesTo hka hkf hpma hmc hfree (Nat.le_refl _)
      (fun h => absurd h (by decide)) (fun _ h => h) (by decide)⟩

/-- **From the entry of `transform` to the first data**: with a plan that reads the lanes, the gathered passes' call of
`__tls_get_addr`, with no transpose before it; else the end of the transpose (`Call.TpEnd`), where the window's first
`2 ^ (N - start)` rows are the lanes' words. Or a stop `Stp`, which has each stop
of a refused `posix_memalign`. -/
theorem Call.Parts.firstData {Stp : MachineState → Prop} (H : c.Parts Ss k Sc St Sg Sr) (E : c.Entry it)
    (he : it = c.sc.tbs 0 + addrOf inTaskDtpoffLabel)
    (hnull : ∀ kf, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf →
      ∀ st, ClaimNull (growCalls kf) st → Stp st) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨
      (ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ ∃ g, c.AtTls k g st) ∨
      (¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ c.a.windowRows = 2 ^ c.a.N ∧ c.TpEnd k it st ∧
        ∀ r < 2 ^ (c.a.N - c.a.start), ∀ l < c.a.numNtts,
          BytesAt st.data.dmem (off c.a.w (8 * (r * c.a.numNtts + l))) ((c.a.lane l).getD r 0).toBytes))
      ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨kt, hkt⟩ := H.tile
  obtain ⟨kf, hkf, hcal⟩ := H.callees
  obtain ⟨kr, hkr⟩ := H.register
  obtain ⟨ka, hka⟩ := H.alloc
  have hp := E.pre
  have hroom := H.room
  have hclaim := H.claimStack
  have hS : tlmStack (c.rt.budget + 128) + 624 ≤ c.S := by
    have h5 : tlmStack (c.rt.budget + 128) = ProverX64V3Clmul.Ntt.Transpose.tlmFrame + 56 + (c.rt.budget + 128) := rfl
    have h6 : ProverX64V3Clmul.Ntt.Transpose.tlmFrame = 176 := rfl
    omega
  have hSg : Sg + drainFrame + 624 ≤ c.S := by
    have : drainFrame = 128 := rfl
    omega
  have fin : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start → ∀ st, c.TpEnd k it st →
      ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start ∧ c.a.windowRows = 2 ^ c.a.N ∧ c.TpEnd k it st ∧
        ∀ r < 2 ^ (c.a.N - c.a.start), ∀ l < c.a.numNtts,
          BytesAt st.data.dmem (off c.a.w (8 * (r * c.a.numNtts + l))) ((c.a.lane l).getD r 0).toBytes :=
    fun hrl st h => by
      obtain ⟨σ, ls, hL⟩ : ∃ σ ls, c.Late it σ ls st.data.dmem := by
        rcases h with ⟨-, _, σ, ls, -, hL⟩ | ⟨-, _, σ, ls, -, hL⟩ <;> exact ⟨σ, ls, hL⟩
      exact ⟨hrl, hp.rows_full hrl, h, fun r hr l hl => hL.core.out.row hp hr hl⟩
  refine (H.start E he).bind fun s1 h1 => ?_
  rcases h1 with ⟨g, hA⟩ | ⟨g, hA⟩ | ⟨g, hA⟩
  · have hrl := hA.p.1.plan.noLanes
    exact (Call.InlT.toEnd H.code hkt hcal (fun _ => E.tile_lines) hp E.itOk E.arg H.tlsStack E.offShared E.pub E.inl
      E.tls E.caller E.callerPool E.inTaskTls hS H.tls H.plt he hA).mono fun st h => by
        rcases h with h | h
        · exact .inl (hnull kf hkf st h)
        · exact .inr (.inr (fin hrl st h))
  · have hrl := hA.p.1.plan.noLanes
    exact (Call.PoolT.toEnd H.code hp E.itOk E.arg H.tlsStack E.offShared E.pub E.inl E.caller E.callerPool E.inTaskTls
      hSg H.tls H.plt he (Call.PoolT.transposedNull E.lanes H.code hkt hkr hka hkf hp H.tlsStack E.offShared E.pub E.tp
        E.inl E.tls hSg (by omega) H.drain hA) hA).mono fun st h =>
          h.imp (hnull kf hkf st) fun h => .inr (fin hrl st h)
  · exact .done _ (.inr (.inl ⟨hA.1.p.2, g, hA⟩))

end

end

#guard_axioms Call.Parts.firstData

end ProverX64V3Clmul.Ntt.Transform
