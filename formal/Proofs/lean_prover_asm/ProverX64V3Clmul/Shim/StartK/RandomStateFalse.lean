module

public import ProverX64V3Clmul.Shim.StartK.RandomStateWalk
public import ProverAsm.Runtime.X64.Hrk.BadMask
import all ProverX64V3Clmul.Shim.StartK.RandomStateWalk
import ProverX64V3Clmul.Runtime.SetupStopDef
import ProverAsm.Heavy

/-!
# `RandomStateSpec` is false where the constant of the path's test has other bytes (x86-64)

`RandomStateSpec` asks that `RandomState::new` returns from every state of its precondition. That precondition asks that the 16 bytes at `.LCPI1124_0` are mapped, not which bytes they are.

- **`random_bad`**: from a state of that precondition with keys not drawn and `BadCall` the run comes to `core::result::unwrap_failed`. Its premises are the pinned code and `__tls_get_addr`'s contract, which has a return as its end;
- `met_first`: of two ends that a run surely comes to, one is met first, and from there the run surely comes to the other;
- **`not_randomStateSpec`**: so `RandomStateSpec` is false on each host that has the code, if there is such a state, `unwrap_failed` never leads to the return address of this call, and that address never leads to `unwrap_failed`.

**Not said.** These bytes are not the pinned image's, so nothing here is on a process that is loaded from it, and nothing on `RandomState::new` with the image's bytes.
A host where `unwrap_failed` comes back is not refuted. No end theorem is false by this: one premise of some of them is.
-/

namespace ProverX64V3Clmul.Shim.StartK.RandomNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Isa.RandomRandomState
open ProverAsm.Runtime.X64.OutFrame (Ent NoH rtAt0 stack_ok rtpre_callee rtpre_of_rtAt scratch_out scratch_bounds scratch_ret scratchRet_callee not_ent)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept wfro_of)
open ProverX64V3Clmul.Shim.Callees (inRange_exists' apart_of_disj)
open ProverAsm.Runtime (wordOf_congr)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Runtime.Hrk (BadCall unwrapFailedLabel)

public section

/-- An effect surely ends in no empty set. -/
theorem all_false {e : Effects} (h : e.All fun _ ↦ False) : False := by
  induction e with
  | undefined _ ih => exact ih (Kraken.NondetSupportingType.from_hash 0) (h _)
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h

/-- A run surely ends in no empty set, if each call of the library has an answer. -/
theorem no_end [Host] (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) {s : MachineState} (h : Eventually Host.step (fun _ ↦ False) s) : False := by
  induction h with
  | done _ h => exact h
  | step s _ hs _ ih =>
    rcases hs with ⟨hl, hs⟩ | ⟨-, hs⟩
    · obtain ⟨t, ht⟩ := hlv s hl
      exact ih t (hs t ht)
    · exact all_false (all_mono ih hs)

/-- `met_first` for the host's step without the thread's guard. -/
private theorem met_raw [Host] (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) {P Q : MachineState → Prop} {s : MachineState} (h : Eventually Host.step P s) (h' : Eventually Host.step Q s) :
    ∃ x, (P x ∧ Eventually Host.step Q x) ∨ (Q x ∧ Eventually Host.step P x) := by
  by_contra hx
  have hx : ∀ x, ¬ ((P x ∧ Eventually Host.step Q x) ∨ (Q x ∧ Eventually Host.step P x)) := fun x h ↦ hx ⟨x, h⟩
  -- no run ends, so none is there
  have none : Eventually Host.step (fun _ ↦ False) s := by
    induction h with
    | done s hp => exact (hx s (.inl ⟨hp, h'⟩)).elim
    | step s mid hs hm ih =>
      refine .step s _ (stepOn_meet hs) fun x ⟨h1, _, h2⟩ ↦ ih x h1 ?_
      cases h' with
      | done _ hq => exact (hx s (.inr ⟨hq, .step s mid hs hm⟩)).elim
      | step _ mid' hs' hm' => exact hm' x (h2 _ hs')
  exact no_end hlv none

/-- **Of two sure ends one is met first**, in the host's thread, and from there the run surely comes to the other. -/
theorem met_first [Host] (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) {P Q : MachineState → Prop} {s : MachineState} (hb : s.data.fsBase = Host.tp)
    (h : Eventually (step1 Host.exe) P s) (h' : Eventually (step1 Host.exe) Q s) :
    ∃ x, x.data.fsBase = Host.tp ∧ ((P x ∧ Eventually (step1 Host.exe) Q x) ∨ (Q x ∧ Eventually (step1 Host.exe) P x)) := by
  obtain ⟨x, h1 | h1⟩ := met_raw hlv (h.atBase hb) (h'.atBase hb)
  · exact ⟨x, h1.1.2, .inl ⟨h1.1.1, h1.2.guard.mono fun _ h ↦ h.1⟩⟩
  · exact ⟨x, h1.1.2, .inr ⟨h1.1.1, h1.2.guard.mono fun _ h ↦ h.1⟩⟩

section
variable [Host] {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop} {tb : BitVec 64} {σ0 : RtState} {m0 : MachineData}

/-- **`c2` with the keys not drawn**: on to the call. -/
theorem c2_bad {k : Nat} (hp : Placed code k) (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) (hnd : ¬KeysDrawn tb m0.dmem)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH c2 (P2 rt σ0 tb m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k m0 16 (KOut σ0 S tb m0) NoH cX (PX rt σ0 tb m0) g' st' (rtRel σ0.own)) st := by
  have he := he2 (k := k) (d := st.data) (c := c2) rfl (base17 hA) hA.p.2.1
  refine At2.walk hp hA (cuts := [15]) (jt := jumpTable code) wC2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hg : gOf [(24, .ptr 1 0)] (c2.envAt k g st.data) 24 = keysCell tb := by
      show (c2.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (n := 24) (show (c2.regions g)[1]? = some (g 21, 24) from rfl), hA.p.2.1]
      exact BitVec.add_zero _
    refine .done _ ⟨_, At2.next (B := cX) hA hm hpc (σ := [(24, .ptr 1 0)]) (p := 1) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq)
      (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (σ := [(24, .ptr 1 0)]) (B := cX) (ex := [])
        (fun _ _ ↦ rfl) (by decide +kernel) h)) False.elim)
      ⟨rtk_walk F hS hA hA.p.1 he hm (lim := []) (by decide +kernel) (by decide), hg, fun a ha ↦
        (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel) a fun ⟨_, hq, _⟩ ↦ by cases hq).trans
          (hA.p.2.2 a ha), hnd⟩⟩
  · have hd : KeysDrawn tb m0.dmem := by
      have hl : (c2.envAt k g st.data).load 1 16 1 = BitVec.ofNat 64 (wordOf st.data.dmem (keysCell tb + BitVec.ofNat 64 16) 1) := by
        rw [ProverX64V3Clmul.Shim.Drop.loadW,
          Env.base_eq (n := 24) (show (c2.regions g)[1]? = some (g 21, 24) from rfl), hA.p.2.1]
        rfl
      have hc1 : (!CmpOp.apply .eq .W8 ((c2.envAt k g st.data).load 1 16 1) (BitVec.ofNat 64 1)) = false := hc.1
      rw [hl, Bool.not_eq_false'] at hc1
      have hbyte : ∀ n < 256, CmpOp.apply .eq .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = true → n = 1 := by decide +kernel
      refine ⟨fun i hi ↦ ?_, Eq.trans (wordOf_congr fun i hi ↦ ?_) (hbyte _ (wordOf_lt_pow _ _ 1) hc1)⟩ <;>
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      · exact (keys_ok F).1 _ (by omega)
      · exact (hA.p.2.2 _ (.inl ⟨_, List.mem_cons_self, inRange_lt (by omega)⟩)).symm
    exact absurd hd hnd


/-- **`cX` from such a memory**: the leaf comes to `unwrap_failed`. -/
theorem cX_bad {k Sh kl kn kd kc : Nat} (hp : Placed code k)
    (hpl : Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kl) (hpn : Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd) (hpo : Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (h832 : 832 ≤ Sh) (hSh : Sh + 16 ≤ S) (F : Pre rt S SM tb σ0 m0) (hb : BadCall m0.dmem) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH cX (PX rt σ0 tb m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! unwrapFailedLabel) st := by
  have hS : 16 ≤ S := by omega
  have h17 := base17 hA
  have he := he1 (k := k) (d := st.data) (c := cX) (tb := tb) rfl h17
  obtain ⟨⟨hdf, hhole, σ1, hrt, hlive⟩, h24, hkp, hnd⟩ := hA.p
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wCX ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 16 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (cX.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (n := 24) (show (cX.regions g)[0]? = some (g 17, 24) from rfl), h17]
    exact BitVec.add_zero _
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨hdf1, hhole1, σ1', hrt1, hlive1⟩ :=
    rtk_walk F hS hA ⟨hdf, hhole, σ1, hrt, hlive⟩ he hm (lim := [(0, 0, 16)]) (by decide +kernel)
      (by decide)
  have hrbx : reg st1.data .rbx = keysCell tb := (hm.regs .rbx (.var 24) rfl).trans h24
  -- Its entry state: the statics and what it reads are as at this function's entry.
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 16)]) (by decide +kernel)
  have hkp1 : Kp tb m0 st1.data := fun a ha ↦
    (hso1 a fun h ↦ (reads_ok F ha).2.1 (inLim_fr F hS he h)).trans (hkp a ha)
  have h16 : (rspOf m0).toNat % 16 = 8 := F.init.2.2.2.2.2.2.2.1
  have hinit : RandomInit Sh σ1' st1.data := by
    refine RandomInit.later F.init (randomStatics_congr F.init.1 fun r hr i hi ↦
        hkp1 _ (.inl ⟨r, List.mem_cons_of_mem _ hr, inRange_lt hi⟩))
      (fun r hr i hi ↦ hkp1 _ (.inr ⟨r, hr, inRange_lt hi⟩)) ?_ fun p hp ↦ ?_
    · obtain ⟨hS0, -, -⟩ := F.rt.1
      rw [hrsp, rsp_sub (by omega)]
      omega
    · obtain ⟨hmp, hns, hno⟩ := reads_ok F (hrk_reads hp)
      refine ⟨fun h ↦ hns (scratchRet_callee F.rt hSh hrsp h), fun h ↦ ?_⟩
      rcases hrt1.2.2.2 p h with h | h
      · exact hno h
      · unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at hmp
        cases hmp
  -- The leaf's memory has the words and bytes of `BadCall` too.
  have hb1 : BadCall st1.data.dmem := by
    refine ⟨wordAt_same hb.1 fun i hi ↦ hkp1 _ (.inl ⟨(addrOf hrkAvail, 1), ?_, inRange_lt hi⟩), wordAt_same hb.2.1 fun i hi ↦ hkp1 _ (.inl ⟨(addrOf hrkDevice, 8), ?_, inRange_lt (by omega)⟩),
      fun i hi ↦ (hkp1 _ (.inr ⟨((Kraken.label! ".LCPI1124_0").toBitVec, 16), by simp [hrkReads, hrkImageReads], inRange_lt hi⟩)).trans (hb.2.2 i hi)⟩
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)
  exact ProverAsm.Runtime.Hrk.leaf_bad (S := Sh) (σ0 := σ1') h832 hpl hpn hpd hpo hpc.1
    ⟨rtpre_of_rtAt F.rt hSh hrsp hk1 hrt1, hdf1, hinit, fun r hr i hi ↦ by
      rw [hkp1 _ (.inl ⟨r, List.mem_cons_of_mem _ hr, inRange_lt hi⟩)]
      exact (F.keys.2.2.2.1 r (List.mem_cons_of_mem _ hr)).1 i hi⟩ hb1

/-- **`RandomState::new` gives up**: from each state of its precondition with keys not drawn and `BadCall` it comes to `unwrap_failed`. -/
theorem random_bad {k St kl kn kd kc : Nat} (hp : Placed code k)
    (hpl : Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kl) (hpn : Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd) (hpo : Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSt : St + 16 ≤ S) (h848 : 848 ≤ S)
    (F : Pre rt S SM tb σ0 m0) (hnd : ¬KeysDrawn tb m0.dmem) (hb : BadCall m0.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! unwrapFailedLabel) ⟨m0, Kraken.label! entryLabel⟩ := by
  have hS : 16 ≤ S := by omega
  rw [hp.label (j := 0) rfl]
  refine (entry_step hp htls hplt hSt F).bind fun s1 ⟨_, h1⟩ ↦ (c1_step hp F hS h1).bind fun s2 ⟨_, h2⟩ ↦
    (c2_bad hp F hS hnd h2).bind fun s3 ⟨_, h3⟩ ↦ cX_bad (Sh := S - 16) hp hpl hpn hpd hpo (by omega) (by omega) F hb h3

end

end

end ProverX64V3Clmul.Shim.StartK.RandomNew

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.Hrk (BadCall unwrapFailedLabel)

public section

/-- **`RandomStateSpec` is false** with a state of its precondition that has keys not drawn and `BadCall`, where `unwrap_failed` and the return address do not lead to each other. `hlv`: each call of the library has an answer. `hbase`: the state is one of the host's thread. -/
theorem not_randomStateSpec [Host] (hlv : ∀ s : MachineState, Host.library.entry s.pc → ∃ t, Host.library.ans s t) {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop} {tb : BitVec 64} {σ : RtState} {m : MachineData} {k St kl kn kd kc : Nat}
    (hp : Placed ProverX64V3Clmul.Isa.RandomRandomState.code k)
    (hpl : Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kl) (hpn : Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd) (hpo : Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSt : St + 16 ≤ S) (h848 : 848 ≤ S)
    (hdf : CallRule m) (hrt : RtPre rt S σ m) (hk : KeysPre SM tb σ m S) (hnd : ¬KeysDrawn tb m.dmem) (hb : BadCall m.dmem)
    (hbase : m.fsBase = Host.tp)
    (hu : ∀ st : MachineState, st.data.fsBase = Host.tp → st.pc = Kraken.label! unwrapFailedLabel → ¬ Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m) st)
    (hr : ∀ st : MachineState, st.data.fsBase = Host.tp → st.pc = retOf m → ¬ Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! unwrapFailedLabel) st) :
    ¬ RandomStateSpec rt S SM tb := fun h ↦ by
  obtain ⟨x, hx0, hx⟩ := RandomNew.met_first hlv hbase ((h σ m ⟨hdf, hrt, hk⟩).mono fun _ h ↦ h.1)
    (RandomNew.random_bad hp hpl hpn hpd hpo htls hplt hSt h848 ⟨hdf, hrt, hk⟩ hnd hb)
  exact hx.elim (fun h ↦ hr x hx0 h.1 h.2) fun h ↦ hu x hx0 h.1 h.2

end

#guard_axioms RandomNew.random_bad
#guard_axioms not_randomStateSpec

end ProverX64V3Clmul.Shim.StartK
