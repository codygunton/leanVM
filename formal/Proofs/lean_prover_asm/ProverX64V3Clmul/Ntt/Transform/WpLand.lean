module

public import ProverX64V3Clmul.Ntt.Transform.LaInline
import ProverAsm.Heavy

/-!
# `transform`: from the transpose's end past the gathered passes (438 to 820)

The code before the gathered passes ends in one of three states: after a transpose at 439 (`Call.At439t`) or, if the
plan has no gathered pass, at 820 (`Call.At820t`); or, if the first pass reads the lane-major message, at 438 with no
transpose (`Call.AtTls`). From each of them the passes run to 820, or the program stops.

- `Call.PassEnv.from438`: the lane-major branch, from the call of `__tls_get_addr`.
- `Call.PassEnv.land`: all the branches. It ends past the passes (`Call.Past`), or at 820 with no pass.
- `Call.PassEnv.transpose_land`: the same from the transpose's dispatch, inline (424) or on the pool (305).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (tlmStack)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **At 820**: past the gathered passes, or after a transpose with no gathered pass. -/
def Call.Landed (c : Call) (k : Nat) (it : BitVec 64) (st : MachineState) : Prop :=
  c.Past k it st ∨ (planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.start ∧ c.At820t k it st)

end

end

public section

section
variable [Host] {Stp : MachineState → Prop} {k S : Nat} {c : Call} {it : BitVec 64} {st : MachineState} {g : Nat → BitVec 64}

/-- `IN_TASK`'s `tls_index` in memory that differs from the entry's in the frame alone. -/
theorem Call.PassEnv.index (H : c.PassEnv Stp it k S) {d : MachineData}
    (hd : SameOutside c.m0.dmem d.dmem fun p => InRange (rspOf c.m0 - BitVec.ofNat 64 624) 624 p) :
    TlsIndexAt d.dmem (addrOf inTaskTlsIndexLabel) := by
  have hag : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q → d.dmem.get? q = c.m0.dmem.get? q := fun q hq =>
    hd q fun hx => H.inTask.off q hq (.inl (.inl hx))
  obtain ⟨h1, h2, h3⟩ := H.inTask.index
  refine ⟨fun i hi => ?_, h2, h3.of_agree fun i hi => ?_⟩
  · rw [hag _ (ProverAsm.Runtime.inRange_ofLt hi)]
    exact h1 i hi
  · exact hag _ (LocalJob.inRange_add (k := 8) (n := 16) (by omega) (show 16 ≤ 2 ^ 32 by decide))

/-- **The lane-major branch**, from the call of `__tls_get_addr` (438) past all the gathered passes. -/
theorem Call.PassEnv.from438 (H : c.PassEnv Stp it k S) (hA : c.AtTls k g st) :
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ c.Past k it st') st := by
  have hp := H.pre
  have hrl : ReadsLanes c.T c.a.N c.a.numNtts c.a.start := hA.1.p.2
  have hSc : c.rt.budget + 624 ≤ c.S := by
    have := H.stack
    have := H.room
    omega
  refine (Call.tls_call hp H.code hA rfl rfl rfl rfl hSc H.lib.tls H.lib.plt H.arg fun _ hd => H.index hd).bind
    fun s1 h1 => ?_
  have hclear : WordAt s1.data.dmem it 1 0 := by
    refine H.clear.of_agree fun i hi => ?_
    obtain rfl : i = 0 := by omega
    rw [show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _]
    refine h1.frame rfl rfl it fun hx => ?_
    rcases hx with hx | hx | hx | hx
    · exact H.caller.itStack (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))
    · exact H.itOk.2.1 hx
    · exact H.caller.itStack (hp.on_stack hSc (.inr hx))
    · exact ProverAsm.Runtime.not_none_of_some H.itOk.2.2.1 hx
  refine (Call.lanes_pass H hSc H.addr h1 hclear).bind fun s2 h2 => ?_
  rcases h2 with h2 | h2
  · exact .done _ (.inl h2)
  · exact H.passes H.inlRuns _ _ _ s2 (Nat.le_refl _) ⟨Nat.le_refl _, hrl.1⟩ h2

/-- **From the transpose's end, or from 438 with no transpose, to 820**, for every plan: a stop, or `Call.Landed`. -/
theorem Call.PassEnv.land (H : c.PassEnv Stp it k S) (h : c.TpEnd k it st ∨ ∃ g, c.AtTls k g st) :
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ c.Landed k it st') st := by
  rcases h with (⟨hlt, g, σ, ls, hA, hL⟩ | h) | ⟨g, hA⟩
  · exact ((H.head hA hL).bind fun _ h1 => H.all H.inlRuns ⟨Nat.le_refl _, hlt⟩ h1).mono fun _ h => h.imp_right .inl
  · exact .done _ (.inr (.inr h))
  · exact (H.from438 hA).mono fun _ h => h.imp_right .inl

/-- **From the transpose's dispatch to 820**: the inline call (424), the pool's path (305), or 438 with no transpose. -/
theorem Call.PassEnv.transpose_land {kt S' Sc : Nat} (H : c.PassEnv Stp it k S)
    (hkt : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code kt)
    (hcal : ProverX64V3Clmul.Ntt.Transpose.TlmCalleesTo Stp c.rt S' (c.sc.tbs 0) 512) (hS' : tlmStack S' + 624 ≤ c.S)
    (hSc : Sc + 624 ≤ c.S) (htls : TlsGetAddrSpec c.rt Sc (c.sc.tbs 0)) (hv : c.TpShared it)
    (h : (∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g st (rtRel c.σ.own)) ∨
      (∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g st (rtRel c.σ.own)) ∨
        ∃ g, c.AtTls k g st) :
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ c.Landed k it st') st := by
  obtain ⟨kr, hkr⟩ := H.register
  obtain ⟨ka, hka⟩ := H.alloc
  obtain ⟨kf, hkf, hnull⟩ := H.finish
  have hroom := H.room
  have fin : ∀ s1, Stp s1 ∨ c.TpEnd k it s1 →
      Eventually (step1 Host.exe) (fun st' => Stp st' ∨ c.Landed k it st') s1 := fun s1 h1 =>
    h1.elim (fun h1 => .done _ (.inl h1)) fun h1 => H.land (.inl h1)
  rcases h with ⟨g, hA⟩ | ⟨g, hA⟩ | h
  · exact (Call.InlT.toEnd H.code hkt hcal (fun _ => Call.tcap_need H.pre.num_pos H.lanes) H.pre H.itOk H.arg hSc
      H.offShared H.pub H.inl H.tls H.caller H.callerPool
      H.inTask hS' htls H.lib.plt H.addr hA).bind fin
  · exact (Call.PoolT.toEnd H.code H.pre H.itOk H.arg hSc H.offShared H.pub H.inl H.caller H.callerPool H.inTask H.pool
      htls H.lib.plt H.addr (Call.PoolT.transposedStop H.ok hnull
        (fun h => absurd (Nat.le_trans h (Call.tcap_need H.pre.num_pos H.lanes)) (by decide)) H.code hkt hkr hka hkf H.pre hSc
        H.offShared H.pub hv H.inl H.tls
        H.pool (by omega) H.drain hA) hA).bind fin
  · exact H.land (.inr h)

end

end

#guard_axioms Call.PassEnv.from438
#guard_axioms Call.PassEnv.land
#guard_axioms Call.PassEnv.transpose_land

end ProverX64V3Clmul.Ntt.Transform
