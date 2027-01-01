module

public import ProverAsm.Runtime.X64.FinishGrowFs
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Runtime.X64.FinishGrow
public meta import ProverAsm.Runtime.X64.FinishGrowFs
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `finish_grow` of `fiat_shamir_prover`, with its stops told apart

`FinishGrowFs.fg_spec` says that a failed `finish_grow` writes the tag `1` at `out`. It does not say
which failure it was, and it does not show the allocator call. This module proves, beside it and
from the same cuts (its own walks of the same code):

* a capacity of `2^63` or more returns the tag `1` and the alignment `0` at `out + 8`
  (`CapacityOverflow`), with no allocator call;
* a smaller capacity enters `malloc` (`RSI = 0`) or `realloc` with the arguments and the return
  address of the pinned code; from that entry, at the return of that call, RAX is `0` and the run
  returns the tag `1` and the alignment `1` at `out + 8` (an `AllocError`), or RAX is not `0` and the
  run returns the tag `0`.

The allocator's contracts are `MallocSpec` and `ReallocSpec`, used as `fg_spec` uses them. Which
arm a run takes is decided at the return of the call, on that run.
-/

namespace ProverAsm.Runtime.X64.ReserveStop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.FinishGrowFiatShamir
open ProverAsm.Runtime.X64.FinishGrowFs
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.FinishGrow (hdr old nbOf NoH rsp_sub add_ofNat_sub inRange_nat toNat_off
  unm_of_kept wfro_of word_at rtpost_mono old_of_ne old_of_eq bytesOf_congr cZero cZero_spec
  fgGot_sub)

set_option Elab.async false

public section

sym_walk wEntryW := run code (jumpTable code) [25] entry.i entry.S
sym_walk wMalW := run code (jumpTable code) [] mal.i mal.S
sym_walk wPostRW := run code (jumpTable code) [] postR.i postR.S
sym_walk wPostMW := run code (jumpTable code) [] postM.i postM.S

@[expose] public section

/-- `finish_grow` returned the error tag `1` with `a` at `out + 8`. -/
def DoneErr [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BitVec 64)
    (st : MachineState) : Prop :=
  Done rt True S 1 σ0 m0 st ∧ word st.data.dmem (reg m0 .rdi) = 1#64 ∧
    word st.data.dmem (reg m0 .rdi + 8#64) = a

/-- `finish_grow` returned the tag `0` (and the block). -/
def DoneOk [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) :
    Prop :=
  Done rt True S 1 σ0 m0 st ∧ word st.data.dmem (reg m0 .rdi) = 0#64

/-- `st1` is at the entry of the allocator call that `finish_grow` (placed at `k`, entered at `m0`)
makes: `malloc` for an empty block (RSI = 0), else `realloc`; with their arguments and the return
address of the call. -/
def AllocEntered [Host] (k : Nat) (m0 : MachineData) (st1 : MachineState) : Prop :=
  (reg m0 .rsi = 0 →
    st1.pc = Kraken.label! "malloc" ∧ reg st1.data .rdi = reg m0 .rcx ∧
      retOf st1.data = Host.addrOf (k + 28)) ∧
  (reg m0 .rsi ≠ 0 →
    st1.pc = Kraken.label! "realloc" ∧ reg st1.data .rdi = reg m0 .rdx ∧
      reg st1.data .rsi = reg m0 .rcx ∧ retOf st1.data = Host.addrOf (k + 18))

/-- `r` is the return of the allocator call entered at `st1`; RAX null: the run goes on to the error
return with the alignment `1`; RAX not null: to the return with the tag `0`. -/
def AllocReturned [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData)
    (st1 r : MachineState) : Prop :=
  r.pc = retOf st1.data ∧ rspOf r.data = rspOf st1.data + 8#64 ∧
    ((reg r.data .rax = 0#64 ∧ Eventually (step1 Host.exe) (DoneErr rt S σ0 m0 1#64) r) ∨
     (reg r.data .rax ≠ 0#64 ∧ Eventually (step1 Host.exe) (DoneOk rt S σ0 m0) r))

/-- **`finish_grow`'s stops, told apart.** -/
def FgStopRes [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (2 ^ 63 ≤ (reg m0 .rcx).toNat ∧ DoneErr rt S σ0 m0 0#64 st) ∨
  ((reg m0 .rcx).toNat < 2 ^ 63 ∧ AllocEntered k m0 st ∧
    Eventually (step1 Host.exe) (AllocReturned rt S σ0 m0 st) st)

end

theorem nbOf_one (m : MachineData) : nbOf 1 m = (reg m .rcx).toNat := by
  unfold nbOf; rw [Nat.one_mul]

theorem cPos_false [Kraken.Labels] {env : Env} (h : cPos.eval env = false) :
    2 ^ 63 ≤ (env.vars 2).toNat := by
  simp only [cPos, SBool.eval, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.and_self, BitVec.msb_eq_decide, Bool.not_eq_false', decide_eq_true_eq] at h
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

omit [Host] in
theorem g17_eq {g : Nat → BitVec 64} (hf : Fixed m0 32 g) : g 17 = rspOf m0 - BitVec.ofNat 64 32 := by
  rw [← hf.base]; bv_omega

/-- The frame's region at a cut inside the function. -/
theorem mid_region0 {i ret : Nat} {rax : List (Reg64 × Sym)} {g : Nat → BitVec 64}
    {d : MachineData} (hf : Fixed m0 32 g) :
    ((mid i ret rax).envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 32, 40) := by
  show some (g 17, 40) = _
  rw [g17_eq hf]

theorem mid_region1 {i ret : Nat} {rax : List (Reg64 × Sym)} {g : Nat → BitVec 64}
    {d : MachineData} (hf : Fixed m0 32 g) :
    ((mid i ret rax).envAt k g d).regions[1]? = some (reg m0 .rdi, 24) := by
  show some (g 5, 24) = _
  rw [show g 5 = reg m0 .rdi from hf.regs .rdi]

theorem entry_region0 {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed m0 32 g) :
    (entry.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 32, 40) := by
  show some (g 17, 40) = _
  rw [g17_eq hf]

theorem entry_region1 {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed m0 32 g) :
    (entry.envAt k g d).regions[1]? = some (reg m0 .rdi, 24) := by
  show some (g 5, 24) = _
  rw [show g 5 = reg m0 .rdi from hf.regs .rdi]

/-- RSP at a cut after a call returns: the frame's base and 8. -/
theorem rsp_post {i : Nat} {rax : List (Reg64 × Sym)} {O : BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 32 O NoH (mid i 0 rax) P g st rel) :
    rspOf st.data = rspOf m0 - BitVec.ofNat 64 32 + 8#64 := by
  rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 0 8) rfl]
  show ((mid i 0 rax).envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [Env.base_eq (env := (mid i 0 rax).envAt k g st.data) (b := rspOf m0 - BitVec.ofNat 64 32)
    (n := 40) (mid_region0 hA.fixed)]
  rfl

/-- The error leaves of the allocator's return, with the alignment. -/
theorem post_leaf_errW {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hm : Match ((mid i 0 [(.rax, .var 20)]).envAt k g st.data) S' st'.data)
    (hb1 : ((mid i 0 [(.rax, .var 20)]).envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24))
    (hz : (cZero (.var 20)).eval ((mid i 0 [(.rax, .var 20)]).envAt k g st.data) = true)
    (hw : ∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit 1, t))
    (hw8 : ∀ t < 8, findWrite 1 (8 + t) S'.mem = some (.lit 1, t)) :
    word st'.data.dmem (reg m0 .rdi) = 1#64 ∧ g 20 = 0 ∧
      word st'.data.dmem (reg m0 .rdi + 8#64) = 1#64 := by
  have h0 := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) hw
  have h8 := word_at hm (r := 1) (off := 8) (v := .lit 1) hb1 (by decide) hw8
  rw [BitVec.add_zero] at h0
  exact ⟨h0, of_decide_eq_true (cZero_spec hz).symm, h8⟩

/-- **After `realloc`**, told apart. -/
theorem postR_stepW (hp : NativeRustcX64.Placed code k) (hS : 32 ≤ S)
    (hpre : FgPreFs rt S 1 σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ0 S 1 m0) NoH postR (PostP rt True σ0 S 1 m0) g st (rtRel (Rls σ0 1 m0))) :
    Eventually (step1 Host.exe) (fun st' =>
      (g 20 = 0 ∧ DoneErr rt S σ0 m0 1#64 st') ∨ (g 20 ≠ 0 ∧ DoneOk rt S σ0 m0 st')) st := by
  have hb1 := mid_region1 (k := k) (i := 18) (ret := 0) (rax := [(.rax, .var 20)]) (d := st.data) hA.fixed
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostRW ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨h1, h2, h3⟩ := post_leaf_errW hm hb1 hc.1 (by decide +kernel) (by decide +kernel)
    exact .done _ (.inl ⟨h2, post_done hpre hS hA hm hpc (lim := [(1, 0, 24)])
      (by decide +kernel) (by decide +kernel) (.inl ⟨h1, h2, h3⟩), h1, h3⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨h1, h2, h3⟩ := post_leaf_ok hm hb1 hc.1 (by decide +kernel) (by decide +kernel)
    exact .done _ (.inr ⟨h2, post_done hpre hS hA hm hpc (lim := [(1, 0, 24)])
      (by decide +kernel) (by decide +kernel) (.inr ⟨h1, h2, h3⟩), h1⟩)

/-- **After `malloc`**, told apart. -/
theorem postM_stepW (hp : NativeRustcX64.Placed code k) (hS : 32 ≤ S)
    (hpre : FgPreFs rt S 1 σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ0 S 1 m0) NoH postM (PostP rt True σ0 S 1 m0) g st (rtRel (Rls σ0 1 m0))) :
    Eventually (step1 Host.exe) (fun st' =>
      (g 20 = 0 ∧ DoneErr rt S σ0 m0 1#64 st') ∨ (g 20 ≠ 0 ∧ DoneOk rt S σ0 m0 st')) st := by
  have hb1 := mid_region1 (k := k) (i := 28) (ret := 0) (rax := [(.rax, .var 20)]) (d := st.data) hA.fixed
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostMW ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have hz : (SBool.not (cZero (.var 20))).eval (postM.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at hz
    obtain ⟨h1, h2, h3⟩ := post_leaf_ok hm hb1 hz (by decide +kernel) (by decide +kernel)
    exact .done _ (.inr ⟨h2, post_done hpre hS hA hm hpc (lim := [(1, 0, 24)])
      (by decide +kernel) (by decide +kernel) (.inr ⟨h1, h2, h3⟩), h1⟩)
  · intro st' ⟨hm, hc, hpc⟩
    have hz : (SBool.not (cZero (.var 20))).eval (postM.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hz
    obtain ⟨h1, h2, h3⟩ := post_leaf_errW hm hb1 hz (by decide +kernel) (by decide +kernel)
    exact .done _ (.inl ⟨h2, post_done hpre hS hA hm hpc (lim := [(1, 0, 24)])
      (by decide +kernel) (by decide +kernel) (.inl ⟨h1, h2, h3⟩), h1, h3⟩)

/-- From the post cut of an allocator call entered at `st1`: the return, and the rest by cases. -/
theorem returned_of_post {st1 st2 : MachineState} {i : Nat} {g : Nat → BitVec 64}
    (hpc1 : retOf st1.data = Host.addrOf (k + i))
    (hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 32)
    (hA : At2 k m0 32 (Out σ0 S 1 m0) NoH (mid i 0 [(.rax, .var 20)]) (PostP rt True σ0 S 1 m0) g st2
      (rtRel (Rls σ0 1 m0)))
    (hD : Eventually (step1 Host.exe) (fun st' =>
      (g 20 = 0 ∧ DoneErr rt S σ0 m0 1#64 st') ∨ (g 20 ≠ 0 ∧ DoneOk rt S σ0 m0 st')) st2) :
    Eventually (step1 Host.exe) (AllocReturned rt S σ0 m0 st1) st2 := by
  have hrax : reg st2.data .rax = g 20 := hA.m.regs .rax (.var 20) rfl
  refine .done _ ⟨hA.pc.trans (by rw [hpc1]; rfl), by rw [rsp_post hA, hrsp1], ?_⟩
  by_cases h0 : g 20 = 0
  · exact .inl ⟨by rw [hrax]; exact h0, hD.mono fun d hd => (hd.resolve_right fun h => h.1 h0).2⟩
  · exact .inr ⟨by rw [hrax]; exact h0, hD.mono fun d hd => (hd.resolve_left fun h => h0 h.1).2⟩

/-- **The call of `malloc`**, capacity `0`, with the entry and the return told. -/
theorem mal_stepW (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr) (hS : Sr + 32 ≤ S)
    (hpre : FgPreFs rt S 1 σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 32 (Out σ0 S 1 m0) NoH mal (MalP rt σ0 1 m0) g st) :
    Eventually (step1 Host.exe) (fun st1 => (reg m0 .rcx).toNat < 2 ^ 63 ∧ AllocEntered k m0 st1 ∧
      Eventually (step1 Host.exe) (AllocReturned rt S σ0 m0 st1) st1) st := by
  have hS32 : 32 ≤ S := by omega
  have hreg : (mal.envAt k g st.data).regions = frameRs m0 := mid_regions hA
  obtain ⟨hdf, hc0, hb, hinv0, hgs0, hh0⟩ := hA.p
  have hold := old_of_eq (size := 1) hc0
  have hmalT := ProverAsm.Contract.Commit.Room.mallocTo_of hmal (n := nbOf 1 m0) hpre.2.2.1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wMalW ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st1 ⟨hm, hc, hpc⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 32 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (mal.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := mal.envAt k g st.data) (b := rspOf m0 - BitVec.ofNat 64 32)
      (n := 40) (mid_region0 hA.fixed)]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hinv0 fun a ha =>
    hso1 a fun h => (inLim_ent hpre hS32 hreg (by decide) h).2 (.inl ha)
  have hPc := rtpre_callee hpre hS hrsp hk1 hinv (gotSlots_write hpre hS32 hreg (by decide) hgs0 hso1)
  have hrdi : (reg st1.data .rdi).toNat = nbOf 1 m0 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi (.var 2) rfl, nb_eq hA.fixed]; rfl
  have hrdi' : reg st1.data .rdi = reg m0 .rcx :=
    (hm.regs .rdi (.var 2) rfl).trans (hA.fixed.regs .rcx)
  have hE : Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 32 (Out σ0 S 1 m0) NoH postM
      (PostP rt True σ0 S 1 m0) g' st2 (rtRel (Rls σ0 1 m0))) st1 := by
    refine Eventually.mono (At2.call hA.toRel hm hpc (hmalT σ0)
      ⟨hPc, hrdi, (by call_rule hm.df.trans hdf)⟩ rfl (σ := [])
      (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, 32)]) (clim := []) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
    intro st2 ⟨⟨⟨σ1, hal⟩, hF⟩, hdf2⟩
    have hpost := hal.1
    have hh2 : HoleKept m0 st2.data := (hh0.trans (HoleKept.of_sameOutside hso1 fun a h =>
      hA.kept _ (inLim_ent hpre hS32 hreg (by decide) h).1)).trans hal.2.2
    refine ⟨CallEff.of_rt hpost (Kept.toRel hk1) (fun a h => .inl (.inl h))
        (fun a h => .inl (Or.elim h .inl fun h => .inr (.inr h)))
        (fun a h => .inl (scratch_out hpre hS hrsp h)) (fun a h => h.elim)
        (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
        (fun r b n hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide : postM.rs.length ≤ 4),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) (h.elim id False.elim)), ?_⟩
    · have he := (regions_ent hpre hS32 hreg hr).2 i hi
      exact h.elim (fun h => he.2 (.inl h)) fun h => h.elim
        (fun h => he.2 (scratch_out hpre hS hrsp h)) fun h => h.elim
    · refine ⟨hdf2, hb, hh2, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, ?_⟩
      · rcases hpost.2.2.2.2.1 a ha with h | h | h
        · exact .inl h
        · exact .inr (.inl (unm_of_kept hk1 h))
        · exact h.elim
      show (reg st2.data .rax = 0 ∧ _) ∨ _
      rcases hal.2.1 with ⟨h0, hlv⟩ | ⟨h0, hH, -, hlv⟩
      · exact .inl ⟨h0, hF h0, hlv⟩
      · refine .inr ⟨h0, handed_up hpre (G := fun _ => False) (fun _ h => h.elim) hk1 hH,
          fun i hi => ?_, ?_⟩
        · simp [hdr, hc0, NativeRustcX64.bytesOf] at hi
        · rw [hlv, hold]
          rfl
  have hb' : (reg m0 .rcx).toNat < 2 ^ 63 := by rw [← nbOf_one]; exact hb
  refine .done st1 ⟨hb', ?_, hE.bind fun st2 ⟨g', hA2⟩ =>
    returned_of_post hpc.2 hrsp hA2 (postM_stepW hp (by omega) hpre hA2)⟩
  exact ⟨fun _ => ⟨hpc.1, hrdi', hpc.2⟩, fun h => absurd hc0 h⟩

/-- **The entry's walk**, with the stops told apart: a capacity of `2^63` or more returns the error
with the alignment `0`; capacity `0` goes to `mal`; else the call of `realloc`, entered and returned
as told. -/
theorem entry_stepW (hp : NativeRustcX64.Placed code k) (hre : ReallocSpec rt Sr) (hS : Sr + 32 ≤ S)
    (hpre : FgPreFs rt S 1 σ0 m0) :
    Eventually (step1 Host.exe) (fun st' =>
      (2 ^ 63 ≤ (reg m0 .rcx).toNat ∧ DoneErr rt S σ0 m0 0#64 st') ∨
      (∃ g', At2 k m0 32 (Out σ0 S 1 m0) NoH mal (MalP rt σ0 1 m0) g' st') ∨
      ((reg m0 .rcx).toNat < 2 ^ 63 ∧ AllocEntered k m0 st' ∧
        Eventually (step1 Host.exe) (AllocReturned rt S σ0 m0 st') st'))
      ⟨m0, Host.addrOf k⟩ := by
  have hS32 : 32 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS32
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hreT := ProverAsm.Contract.Commit.Room.reallocTo_of hre (n := nbOf 1 m0) hpre.2.2.1
  have hb1 := entry_region1 (k := k) (d := m0) hA.fixed
  have hnb := nb_eq (g := g0 m0) hA.fixed
  have hg4 : g0 m0 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hg3 : g0 m0 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hg2 : g0 m0 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have hcap : ∀ {b : Bool}, (cZero (.var 4)).eval (entry.envAt k (g0 m0) m0) = b →
      b = decide (reg m0 .rsi = 0) := fun h => by rw [cZero_spec h]; rw [← hg4]; rfl
  refine At2.walk hp hA (cuts := [25]) (jt := jumpTable code) wEntryW
    ⟨trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, trivial⟩
  · -- capacity 0: `mal`
    intro st' ⟨hm, hc, hpc⟩
    have hb : nbOf 1 m0 < 2 ^ 63 := by rw [hnb]; exact cPos_spec hc.2.1
    have hc0 : reg m0 .rsi = 0 := of_decide_eq_true (hcap hc.1).symm
    have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)
    have hinv : rt.Inv σ0 st'.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
      hso a fun h => (inLim_ent hpre hS32 hreg (by decide) h).2 (.inl ha)
    exact .done _ (.inr (.inl ⟨_, hA.next (B := mal) hm hpc (σ := []) (p := 4)
      (lim := [(0, 0, 32)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 32)]) (fun _ _ => rfl)
        (by decide +kernel) (h.elim id False.elim)))
      ⟨hm.df.trans hA.p, hc0, hb, hinv,
        gotSlots_write hpre hS32 hreg (by decide) hpre.2.1.2.2.2.2.1 hso,
        HoleKept.of_sameOutside hso fun a h => (inLim_ent hpre hS32 hreg (by decide) h).1⟩⟩))
  · -- the call of `realloc`
    intro st1 ⟨hm, hc, hpc⟩
    have hb : nbOf 1 m0 < 2 ^ 63 := by rw [hnb]; exact cPos_spec hc.2.1
    have hc0 : reg m0 .rsi ≠ 0 := of_decide_eq_false (hcap hc.1).symm
    have hold := old_of_ne (size := 1) hc0
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 32 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := entry.envAt k (g0 m0) m0) (b := rspOf m0 - BitVec.ofNat 64 32)
        (n := 40) (entry_region0 hA.fixed)]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 32)]) (by decide +kernel)
    have hW1 : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 32)] a → Ent σ0 S 1 m0 a :=
      fun a h => inLim_ent hpre hS32 hreg (by decide) h
    have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
      hso1 a fun h => (hW1 a h).2 (.inl ha)
    have hPc := rtpre_callee hpre hS hrsp hk1 hinv
      (gotSlots_write hpre hS32 hreg (by decide) hpre.2.1.2.2.2.2.1 hso1)
    have hrdi : reg st1.data .rdi = reg m0 .rdx := (hm.regs .rdi (.var 3) rfl).trans hg3
    have hrsi : (reg st1.data .rsi).toNat = nbOf 1 m0 := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm.regs .rsi (.var 2) rfl, hnb]; rfl
    have hrsi' : reg st1.data .rsi = reg m0 .rcx := (hm.regs .rsi (.var 2) rfl).trans hg2
    have hl := hpre.2.2.2.1 (reg m0 .rdx, 1 * (reg m0 .rsi).toNat) (by rw [hold]; simp)
    have hG : ∀ a, InRange (reg st1.data .rdi) (1 * (reg m0 .rsi).toNat) a →
        InRegions (old 1 m0) a := fun a h =>
      ⟨_, by rw [hold]; exact List.mem_singleton_self _, by rw [← hrdi]; exact h⟩
    have hE : Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 32 (Out σ0 S 1 m0) NoH postR
        (PostP rt True σ0 S 1 m0) g' st2 (rtRel (Rls σ0 1 m0))) st1 := by
      refine Eventually.mono (At2.call hA.toRel hm hpc (hreT σ0 (1 * (reg m0 .rsi).toNat))
        ⟨hPc, by rw [hrdi]; exact hl.1, by rw [hrdi]; exact fun i hi => hk1 _ (hl.2.1 i hi),
          by rw [hrdi]; exact hl.2.2,
          by rw [hrdi]; exact old_not_scratch hpre hS hrsp (r := (reg m0 .rdx, _)) (by rw [hold]; simp),
          hrsi, (by call_rule hm.df.trans hA.p)⟩ rfl (σ := [])
        (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, 32)]) (clim := []) (cp := [])
        (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨
          InRange (reg st1.data .rdi) (1 * (reg m0 .rsi).toNat) a ∨
          (st1.data.dmem.get? a).isNone)
        (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
      intro st2 ⟨⟨σ1, hcase, hhk⟩, hdf2⟩
      have hpost : RtPostFree rt Sr σ0 σ1 (InRange (reg st1.data .rdi) (1 * (reg m0 .rsi).toNat))
          st1.data st2.data := by
        rcases hcase with ⟨-, -, h, -⟩ | ⟨-, h, -⟩
        · exact (rtpost_mono h fun _ h => h.elim).give _
        · exact h
      refine ⟨CallEff.of_rt_free hpost (Kept.toRel hk1) (fun a h => .inl (.inl h))
          (fun a h => .inl (Or.elim h .inl fun h => .inr (.inr h)))
          (fun a h => .inl (scratch_out hpre hS hrsp h)) (fun a h => .inl (.inr (hG a h)))
          (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
        (fun c hc => by cases hc), fresh2_none (by decide : postR.rs.length ≤ 4),
        (fun q hq => by cases hq), (fun q hq => by cases hq),
        fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _)
          (by decide +kernel) (h.elim id False.elim)), ?_⟩
      · have he := (regions_ent hpre hS32 hreg hr).2 i hi
        exact h.elim (fun h => he.2 (.inl h)) fun h => h.elim
          (fun h => he.2 (scratch_out hpre hS hrsp h)) fun h => he.2 (.inr (.inr (hG _ h)))
      · refine ⟨hdf2, hb, (HoleKept.of_sameOutside hso1 fun a h => (hW1 a h).1).trans hhk, σ1,
          ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, ?_⟩
        · rcases hpost.2.2.2.2.1 a ha with h | h | h
          · exact .inl h
          · exact .inr (.inl (unm_of_kept hk1 h))
          · exact .inr (.inr (hG a h))
        show (reg st2.data .rax = 0 ∧ _) ∨ _
        rcases hcase with ⟨h0, hF, -, hlv⟩ | ⟨h0, -, hH, -, hby, hlv⟩
        · exact .inl ⟨h0, hF, hlv⟩
        · refine .inr ⟨h0, handed_up hpre hG hk1 hH, ?_, ?_⟩
          · rw [hrdi, old_bytes hso1 hW1 hc0 (Nat.min_le_left _ _)] at hby
            exact hby
          · rw [hlv, hrdi, hold]
            rfl
    have hb' : (reg m0 .rcx).toNat < 2 ^ 63 := by rw [← nbOf_one]; exact hb
    refine .done st1 (.inr (.inr ⟨hb', ?_, hE.bind fun st2 ⟨g', hA2⟩ =>
      returned_of_post hpc.2 hrsp hA2 (postR_stepW hp (by omega) hpre hA2)⟩))
    exact ⟨fun h => absurd h hc0, fun _ => ⟨hpc.1, hrdi, hrsi', hpc.2⟩⟩
  · -- a capacity of `2^63` or more: the error
    intro st' ⟨hm, hc, hpc⟩
    have hbig : 2 ^ 63 ≤ (reg m0 .rcx).toNat := by
      have := cPos_false hc.1
      rwa [show (entry.envAt k (g0 m0) m0).vars 2 = reg m0 .rcx from hg2] at this
    obtain ⟨h1, h2, hdf', -, hpost, hso, -⟩ := exit_rt hpre hS32 hA.toRel hreg hm hpc
      (lim := [(0, 0, 32), (1, 0, 24)]) (by decide +kernel) (by decide +kernel) hA.p
      (σ1 := σ0) ⟨hpre.2.1.2.1, hpre.2.1.2.2.1, RtTail.refl hpre.2.1.2.2.2.2.1, fun a h => .inl h⟩
    have hw := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) (by decide +kernel)
    have hw8 := word_at hm (r := 1) (off := 8) (v := .lit 0) hb1 (by decide) (by decide +kernel)
    rw [BitVec.add_zero] at hw
    have hge : 2 ^ 63 ≤ nbOf 1 m0 := by rw [hnb]; exact cPos_neg hc.1
    exact .done _ (.inl ⟨hbig, ⟨h1, h2, hdf', σ0, hpost, fun a h => .inl h,
      .inl ⟨hw, rfl, HoleKept.of_sameOutside hso fun _ h => h.1, .inl hge⟩⟩, hw, hw8⟩)

/-- **`finish_grow` meets its contract with its stops told apart**, given the allocator's. -/
theorem fg_stop (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 32 ≤ S) (hpre : FgPreFs rt S 1 σ0 m0) :
    Eventually (step1 Host.exe) (FgStopRes k rt S σ0 m0) ⟨m0, Host.addrOf k⟩ :=
  Eventually.bind (entry_stepW hp hre hS hpre) fun st h => by
    rcases h with h | ⟨g, h⟩ | h
    · exact .done _ (.inl h)
    · exact (mal_stepW hp hmal hS hpre h).mono fun st1 h1 => .inr h1
    · exact .done _ (.inr h)

end

end

end ProverAsm.Runtime.X64.ReserveStop
