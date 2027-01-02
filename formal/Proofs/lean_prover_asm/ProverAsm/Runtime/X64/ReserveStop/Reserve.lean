module

public import ProverAsm.Runtime.X64.ReserveFs
public import ProverAsm.Runtime.X64.ReserveStop.FgStop
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Runtime.X64.Reserve
public meta import ProverAsm.Runtime.X64.ReserveFs
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `do_reserve_and_handle` of `fiat_shamir_prover`, with its stops told apart

`ReserveFs.reserve_fs_spec` ends in `AtStop` on a failure. This module decides the failure by the
inputs, on the run (no determinism of the allocator is assumed):

1. `2^64 ≤ len + additional`: the run reaches cut 28 and from there `handle_error` with RDI `0`.
2. `len + additional < 2^64` and the new capacity `n ≥ 2^63`: it reaches the entry of `finish_grow`
   with RCX `n` and the return address of directive 19, and from there `handle_error` with RDI `0`.
3. `len + additional < 2^64` and `n < 2^63`: the same entry; from there the allocator's entry
   (`FgStop.AllocEntered`), and at the return of that call either RAX `0` and `handle_error` with
   RDI `1`, or RAX not `0` and the return of the reserve with `ReservePostFor`.

`n` is `max 8 (max (len + additional) (2 * cap))` with `2 * cap` in `Nat`; `cap < 2^63` comes from
the live block of the header.
-/

namespace ProverAsm.Runtime.X64.ReserveStop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.ReserveFiatShamir
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of NoH bytesOf_congr)
open ProverAsm.Runtime.X64.Reserve (OutR EntR RlsR frameR pre_parts stack_okR frame_factsR cut_regionsR
  regions_entR okq inLim_entR not_entR RtAtR bytesAt_prefix apart_of wordAt_at load_wordAt
  inLim_frame rtpre_calleeR inLim_outR entry_atR g0R sumS dblS m1S max_ite ult_eq cOvf
  not_got_stackR frame_not_got raw_not_got)
open ProverAsm.Runtime.X64.ReserveFs (ncapFsS PostQFs ncapFs_spec ncapFs_le)

set_option Elab.async false

public section

sym_walk wEntryR := run code (jumpTable code) [28] ReserveFs.entry.i ReserveFs.entry.S
sym_walk wOvfR := run code (jumpTable code) [] ReserveFs.ovf.i ReserveFs.ovf.S
sym_walk wPostR2 := run code (jumpTable code) [] ReserveFs.post.i ReserveFs.post.S

@[expose] public section

/-- The new capacity of the pinned code, `RawVecInner::grow_amortized` for bytes, in `Nat`. -/
def newCapOf (len cap add : Nat) : Nat := max 8 (max (len + add) (2 * cap))

/-- At `handle_error` with the alignment `a` in RDI (`0`: `CapacityOverflow`). -/
def StopAt [Host] (a : BitVec 64) (s : MachineState) : Prop :=
  s.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg s.data .rdi = a

/-- The return of the reserve, as `ReserveSpec` gives it. -/
def ResReturn [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (h : VecHdr) (m0 : MachineData)
    (s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ ReservePostFor 1 1 rt S σ0 h m0 s.data

/-- `r` is the return of the allocator call entered at `e`: RAX null and `handle_error` with RDI `1`,
or RAX not null and the return of the reserve. -/
def ResReturned [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (h : VecHdr) (m0 : MachineData)
    (e r : MachineState) : Prop :=
  r.pc = retOf e.data ∧ rspOf r.data = rspOf e.data + 8#64 ∧
    ((reg r.data .rax = 0#64 ∧ Eventually (step1 Host.exe) (StopAt 1#64) r) ∨
     (reg r.data .rax ≠ 0#64 ∧ Eventually (step1 Host.exe) (ResReturn rt S σ0 h m0) r))

/-- **The refusal path**, from the entry `st1` of `finish_grow`: the allocator's entry, then its
return, then the cases. -/
def Refusal [Host] (kf : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (st1 : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun e => AllocEntered kf st1.data e ∧
    Eventually (step1 Host.exe) (ResReturned rt S σ0 h m0 e) e) st1

/-- The state at the entry of `finish_grow`, called from the reserve placed at `kr`, with the new
capacity `n`. -/
def AtFg [Host] (kr kf n : Nat) (s : MachineState) : Prop :=
  s.pc = Host.addrOf kf ∧ reg s.data .rcx = BitVec.ofNat 64 n ∧ retOf s.data = Host.addrOf (kr + 19)

/-- **Where the reserve goes**, by its inputs. -/
def ResStopRes [Host] (kr kf : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (2 ^ 64 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ∧ st.pc = Host.addrOf (kr + 28) ∧
    Eventually (step1 Host.exe) (StopAt 0#64) st) ∨
  ((reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64 ∧
    2 ^ 63 ≤ newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat ∧
    AtFg kr kf (newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat) st ∧
    Eventually (step1 Host.exe) (StopAt 0#64) st) ∨
  ((reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64 ∧
    newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat < 2 ^ 63 ∧
    AtFg kr kf (newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat) st ∧
    Refusal kf rt S σ0 h m0 st)

/-- The ghosts after `finish_grow`: `PostQFs`, the tag `tagv` and, for the tag `1`, the alignment `a`. -/
def PostQW [Host] (rt : Runtime) (σ0 : RtState) (S size : Nat) (h : VecHdr) (m0 : MachineData)
    (tagv a : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PostQFs rt True σ0 S size h m0 g d ∧ g 21 = tagv ∧ (tagv = 1#64 → g 22 = a)

end

theorem cOvf_lt [Kraken.Labels] {env : Env} (hov : cOvf.eval env = false) :
    (env.vars 3).toNat + (env.vars 4).toNat < 2 ^ 64 := by
  simp only [cOvf, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    bne_eq_false_iff_eq, BitVec.unsigned] at hov
  have := BitVec.toNat_add (env.vars 3) (env.vars 4)
  omega

/-- **The new capacity**, exactly, for a capacity below `2^63`. -/
theorem ncapFs_eq [Kraken.Labels] {env : Env} (hov : cOvf.eval env = false)
    (hcap : (env.load 1 0 8).toNat < 2 ^ 63) :
    (ncapFsS.eval env).toNat =
      newCapOf (env.vars 4).toNat (env.load 1 0 8).toNat (env.vars 3).toNat := by
  have hs : (sumS.eval env).toNat = (env.vars 3).toNat + (env.vars 4).toNat := by
    simp only [cOvf, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      bne_eq_false_iff_eq, BitVec.unsigned] at hov
    simp only [sumS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    have := BitVec.toNat_add (env.vars 3) (env.vars 4)
    omega
  have hd : (dblS.eval env).toNat = 2 * (env.load 1 0 8).toNat := by
    simp only [dblS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add]
    omega
  have e1 : m1S.eval env = if (!(sumS.eval env).ult (dblS.eval env) &&
      !(sumS.eval env) == (dblS.eval env)) = true then sumS.eval env else dblS.eval env := by
    simp only [m1S, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have e2 : ncapFsS.eval env = if (!(m1S.eval env).ult (BitVec.ofNat 64 9)) = true then m1S.eval env
      else BitVec.ofNat 64 8 := by
    simp only [ncapFsS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have hm := max_ite (sumS.eval env) (dblS.eval env)
  rw [← e1] at hm
  have hcs : (m1S.eval env).toNat = (sumS.eval env).toNat ∨
      (m1S.eval env).toNat = (dblS.eval env).toNat := by
    rw [e1]; split
    · exact .inl rfl
    · exact .inr rfl
  have h9 : (BitVec.ofNat 64 9).toNat = 9 := rfl
  have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
  unfold newCapOf
  rw [e2, ult_eq]
  by_cases h : (m1S.eval env).toNat < 9
  · simp only [h9, h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, h8]
    rcases hcs with hc | hc <;> omega
  · simp only [h9, h, decide_false, Bool.not_false, ite_true]
    rcases hcs with hc | hc <;> omega

section
variable [Host] {k kf : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : VecHdr}
  {m0 : MachineData}

/-- A live block of a header has fewer than `2^56` bytes, so its capacity is below `2^63`. -/
theorem cap_lt (hpre : ReservePreFor 1 1 false rt S σ0 h m0) : h.cap.toNat < 2 ^ 63 := by
  by_cases h0 : h.cap = 0
  · simp [h0]
  · have h0' : ¬h.cap = 0#64 := h0
    have hb : (h.ptr, 1 * h.cap.toNat) ∈ h.block 1 := by simp [VecHdr.block, h0']
    have := ((hpre.2.1.2.2.1).2.2 _ ((hpre.2.2.2.2.1 _ hb).1)).2.2.2.1
    exact Nat.lt_trans (by simpa using this) (show 2 ^ 56 < 2 ^ 63 by decide)

/-- The overflow stop: `handle_error` with RDI `0`. -/
theorem ovf_stopW (hp : NativeRustcX64.Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    {size : Nat}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH ReserveFs.ovf (fun _ _ => True) g st) :
    Eventually (step1 Host.exe) (StopAt 0#64) st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wOvfR ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st' ⟨hm, hc, hpc⟩
  refine .done _ ⟨hpc.1, ?_⟩
  show st'.data.regs.get64 .rdi = 0#64
  rw [hm.regs .rdi (.lit 0) rfl]
  rfl


theorem eventually_at {s : MachineState} {P : MachineState → Prop} {pc : Int64}
    (h : s.pc = pc) (H : Eventually (step1 Host.exe) P ⟨s.data, pc⟩) :
    Eventually (step1 Host.exe) P s := by
  obtain ⟨d, p⟩ := s
  simp only at h
  subst h
  exact H

/-- **After `finish_grow`**, told apart: the tag `1` stops at `handle_error` with the alignment the
callee wrote (`g 22`); else the `RawVecInner` takes the new block and the function returns. -/
theorem post_stepW {size : Nat} (hp : NativeRustcX64.Placed code k)
    (hpre : ReservePreFor size 1 false rt S σ0 h m0)
    (hS48 : 48 ≤ S) (hsize : 0 < size) {tagv a : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH ReserveFs.post (PostQW rt σ0 S size h m0 tagv a) g st
      (rtRel (RlsR σ0 size h))) :
    Eventually (step1 Host.exe) (fun st' => (g 21 = 1#64 ∧ StopAt (g 22) st') ∨
      (g 21 ≠ 1#64 ∧ st'.pc = retOf m0 ∧
        rspOf st'.data = rspOf m0 + 8#64 ∧ ReservePostFor size 1 rt S σ0 h m0 st'.data)) st := by
  obtain ⟨hS1, hS0, hnwa, hapa, holdp, -⟩ := pre_parts hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hreg : (ReserveFs.post.envAt k g st.data).regions = frameR m0 := cut_regionsR (c := ReserveFs.post) rfl hA.fixed
  have hb1 : (ReserveFs.post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by rw [hreg]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPostR2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨hdf, hn1, hn4, -, htag⟩ := hA.p.1
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        (ReserveFs.post.envAt k g st.data) = true := hc.1
    have h21 : g 21 = 1#64 := by
      rcases htag with ⟨h1, -⟩ | ⟨h0, -⟩
      · exact h1
      · exfalso
        have hv : (ReserveFs.post.envAt k g st.data).vars 21 = 0#64 := h0
        simp only [SBool.eval, Sym.eval, hv] at hc1
        revert hc1
        decide
    refine .done _ (.inl ⟨h21, hpc.1, ?_⟩)
    show st'.data.regs.get64 .rdi = g 22
    rw [hm.regs .rdi (.var 22) rfl]
    rfl
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hdf, hn1, hn4, -, htag⟩ := hA.p.1
  have h21 : g 21 ≠ 1#64 := fun h1 => by
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        (ReserveFs.post.envAt k g st.data) = false := hc.1
    have hv : (ReserveFs.post.envAt k g st.data).vars 21 = 1#64 := h1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  obtain ⟨-, σ1, hrt, hhk, hb, hq, hH, hby, hlv⟩ := htag.resolve_left fun h => h21 h.1
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 16)]) (by decide +kernel)
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 16)]) (by decide +kernel)
  have hW : ∀ a, InLim (ReserveFs.post.envAt k g st.data) [(1, 0, 16)] a → EntR σ0 S size h m0 a :=
    fun a hin => inLim_entR hpre hS48 hreg (by decide) hin
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtAtR rt σ0 size h m0 σ1 st'.data :=
    ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hin => not_entR (hrt.2.2.2 a ha) (hW a hin),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
      RtTail.frame hrt.2.2.1 hso (raw_not_got hpre hb1),
      hrt.2.2.2⟩
  have hw0 := wordAt_at hm hb1 (off := 0) (v := .var 20) (by decide) (by decide +kernel)
  have hw8 := wordAt_at hm hb1 (off := 8) (v := .var 22) (by decide) (by decide +kernel)
  rw [BitVec.add_zero] at hw0
  have h20 : g 20 ≠ 0 := fun h0 => by rw [h0] at hn4; simp at hn4
  have hblk : (⟨g 20, g 22⟩ : VecHdr).block size = [(g 22, size * (g 20).toNat)] := by
    unfold VecHdr.block
    split
    · exact absurd ‹_› h20
    · rfl
  have hN : 0 < size * (g 20).toNat := Nat.mul_pos hsize (by omega)
  have hlen : size * (reg m0 .rsi).toNat ≤ size * (g 20).toNat :=
    Nat.mul_le_mul_left _ (by omega)
  have hbad : ∀ j < size * (g 20).toNat, σ0.own (g 22 + BitVec.ofNat 64 j) ∨
      Unm m0 (g 22 + BitVec.ofNat 64 j) ∨ InRegions (h.block size) (g 22 + BitVec.ofNat 64 j) :=
    fun j hj => (hH.2.2 j hj).1
  have hraw : ∀ i < 16, EntR σ0 S size h m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
    (frame_factsR hpre hS48).1 (reg m0 .rdi, 16) (by simp [frameR]) |>.2
  refine .done _ (.inr ⟨h21, h1, h2, σ1, ⟨g 20, g 22⟩, ⟨saved_rt _ h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a ha => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, ⟨hw0, hw8⟩, by show _ ≤ (g 20).toNat; omega,
    by show size * (g 20).toNat < 2 ^ 63; omega, Nat.mod_one _, ?_, ?_, ?_, ?_, ?_, ?_,
    hhk.trans (HoleKept.of_sameOutside hso fun a hin =>
      hA.kept.getRt (fun hr => (hW a hin).2 (Or.elim hr .inl fun h => .inr (.inr h))) (hW a hin).1), hm.df.trans hdf⟩)
  · rcases ha with ha | ha | ha | ha
    · rcases inLim_outR hS0 hS48 hnwa hreg (by decide) ha with ha | ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl (.inl ha)))
    · exact ha.elim
    · rcases ha with ha | ha | ha
      · exact .inl ha
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [hlo]; omega), hlo] at ha ⊢
        omega
      · exact .inr (.inr (.inl (.inr ha)))
    · exact .inr (.inr (.inr ha))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rw [hblk]
    intro b hb'
    rw [List.mem_singleton] at hb'
    subst hb'
    exact ⟨by rw [hlv]; exact List.mem_cons_self .., fun j hj => hk _ (hH.1 j hj), hH.2.1⟩
  · intro j hj
    have hj' : j < size * (g 20).toNat := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj; omega
    rw [hso _ fun hin => not_entR (hbad j hj') (hW _ hin)]
    exact hby j hj
  · rw [hblk]; exact hlv
  · refine .inr fun b hb' => ?_
    rw [hblk, List.mem_singleton] at hb'
    subst hb'
    exact ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, hH.2.2⟩
  · rintro p ⟨r, hr, hin⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := p) (n := 16)
      ((inRange_nat hnwa).mp hin).1 ((inRange_nat hnwa).mp hin).2
    exact not_entR (hrt'.2.2.2 _ ho) (hraw i hi)
  · rw [hblk]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        stackRegion]
      exact ⟨hnwa, by unfold NoWrap; rw [hlo]; omega, hH.2.1⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true,
        stackRegion]
      refine ⟨⟨hapa, apart_of (by omega) hN hraw hbad fun x he hb' => not_entR hb' he⟩,
        apart_of (by omega) hN (P := fun x => (m0.dmem.get? x).isSome ∧ ¬σ0.own x ∧
          ¬InRegions (h.block size) x)
          (Q := fun x => σ0.own x ∨ Unm m0 x ∨ InRegions (h.block size) x)
          (fun i hi => ?_) hbad fun x hx hb' => ?_⟩
      · have ht : (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - S + i := by rw [toNat_add_ofNat _ _ (by omega), hlo]
        exact stack_okR hpre (by omega) (by omega)
      · rcases hb' with hb' | hb' | hb'
        · exact hx.2.1 hb'
        · have := hx.1; unfold Unm at hb'; rw [Option.isNone_iff_eq_none.mp hb'] at this; cases this
        · exact hx.2.2 hb'


/-- **The reserve's stops, told apart by its inputs.** -/
theorem reserve_entryW {Sf : Nat} (hp : NativeRustcX64.Placed code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hSf : Sr + 32 ≤ Sf) (hS : Sf + 48 ≤ S)
    (hpre : ReservePreFor 1 1 false rt S σ0 h m0) :
    Eventually (step1 Host.exe) (ResStopRes k kf rt S σ0 h m0) ⟨m0, Host.addrOf k⟩ := by
  have hsize : 0 < 1 := Nat.one_pos
  have hS48 : 48 ≤ S := by omega
  have hA : At2 k m0 48 (OutR σ0 S 1 h m0) NoH ReserveFs.entry (fun _ d => d.df = false) (g0R m0)
      ⟨m0, Host.addrOf k⟩ := entry_atR (k := k) hpre hS48
  obtain ⟨hS1, hS0, hnwa, hapa, holdp, -⟩ := pre_parts hpre
  have hg4 : g0R m0 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hg3 : g0R m0 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hreg : (ReserveFs.entry.envAt k (g0R m0) m0).regions = frameR m0 :=
    cut_regionsR (c := ReserveFs.entry) rfl hA.fixed
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  refine At2.walk hp hA (cuts := [28]) (jt := jumpTable code) wEntryR ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have hbig := ProverAsm.Runtime.X64.Reserve.cOvf_carry
      (env := ReserveFs.entry.envAt k (g0R m0) m0) hc.1
    rw [show (ReserveFs.entry.envAt k (g0R m0) m0).vars 3 = reg m0 .rdx from hg3,
      show (ReserveFs.entry.envAt k (g0R m0) m0).vars 4 = reg m0 .rsi from hg4] at hbig
    have hAo : ∃ g', At2 k m0 48 (OutR σ0 S 1 h m0) NoH ReserveFs.ovf (fun _ _ => True) g' st' :=
      ⟨_, hA.next (B := ReserveFs.ovf) hm hpc (σ := []) (p := 2) (lim := [(0, 0, 48)])
        (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
        (fun q hq => by cases hq)
        (fun a h => .inl (covered_all (ex := []) (l := ReserveFs.entry.dirty ++ [(0, 0, 48)]) (fun _ _ => rfl)
          (by decide +kernel) (h.elim id False.elim))) trivial⟩
    obtain ⟨g', hAo⟩ := hAo
    exact .done _ (.inl ⟨by omega, hpc, ovf_stopW hp hAo⟩)
  intro st1 ⟨hm, hc, hpc⟩
  have hov : cOvf.eval (ReserveFs.entry.envAt k (g0R m0) m0) = false := hc.1
  obtain ⟨hn1, hn8⟩ := ncapFs_spec hov
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (ReserveFs.entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := ReserveFs.entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hb1 : (ReserveFs.entry.envAt k (g0R m0) m0).base 1 = reg m0 .rdi :=
    Env.base_eq (env := ReserveFs.entry.envAt k (g0R m0) m0) (n := 16) (by rw [hreg]; rfl)
  have hraw := hpre.2.2.1
  have hrsi1 : reg st1.data .rsi = h.cap := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi (.load 1 0 8) rfl]
    show (ReserveFs.entry.envAt k (g0R m0) m0).load 1 0 8 = _
    rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hrdx1 : reg st1.data .rdx = h.ptr := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx (.load 1 8 8) rfl]
    show (ReserveFs.entry.envAt k (g0R m0) m0).load 1 8 8 = _
    rw [load_wordAt (by rw [hb1]; exact hraw.2), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdi1 : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 0 8) rfl]
    show (ReserveFs.entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (env := ReserveFs.entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    rfl
  have hout : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 40 := by
    rw [hrdi1, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
    omega
  have hrcx1 : reg st1.data .rcx = ncapFsS.eval (ReserveFs.entry.envAt k (g0R m0) m0) := hm.regs .rcx ncapFsS rfl
  have hhdr : FinishGrow.hdr st1.data = h := by
    cases h; simp only [FinishGrow.hdr, hrsi1, hrdx1]
  have hold1 : FinishGrow.old 1 st1.data = h.block 1 := by
    unfold FinishGrow.old; rw [hhdr]
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
  have hfr : ∀ a, InLim (ReserveFs.entry.envAt k (g0R m0) m0) [(0, 0, 48)] a →
      (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat :=
    fun a hin => inLim_frame (by omega) hreg hin
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
    hso1 a fun hin => (stack_okR hpre (by have := (hfr a hin).1; omega)
      (by have := (hfr a hin).2; omega)).2.1 ha
  have hPc := rtpre_calleeR hpre hS hrsp hk1 hinv
    (ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.2.1.2.2.2.2.1 hso1
      (frame_not_got hpre hS48 hreg))
  -- the 1 of the new block
  have hnb : 0 < FinishGrow.nbOf 1 st1.data := by
    unfold FinishGrow.nbOf
    rw [hrcx1]
    exact Nat.mul_pos hsize (by omega)
  have hFg : FinishGrowFs.FgPreFs rt Sf 1 σ0 st1.data := by
    have hrsf : (rspOf st1.data - BitVec.ofNat 64 Sf).toNat = (rspOf m0).toNat - 48 - Sf := by
      rw [hrsp, rsp_sub (by rw [h48]; omega), h48]
    refine ⟨(by call_rule hm.df.trans hA.p), hPc, hnb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hold1]
      exact fun b hb => ⟨(hpre.2.2.2.2.1 b hb).1, fun i hi => hk1 _ ((hpre.2.2.2.2.1 b hb).2.1 i hi),
        (hpre.2.2.2.2.1 b hb).2.2⟩
    · intro i hi
      exact hk1 _ (stack_okR hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).1
    · unfold NoWrap; omega
    · unfold Apart; rw [hrsf, hout]; omega
    · intro i hi
      exact (stack_okR hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).2.1
    · rw [hold1]
      intro r hr
      obtain ⟨hnw, -, hap⟩ := holdp r hr
      unfold Apart at hap ⊢
      rw [hlo] at hap
      rw [hrsf, hout]
      omega
    · intro l hl i hi hin
      rw [inRange_nat (by unfold NoWrap; omega), hout] at hin
      exact not_got_stackR hpre (by omega) (by omega) l hl i hi rfl
  have hb0 : (ReserveFs.entry.envAt k (g0R m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [hreg]; rfl
  have hbase0 : (ReserveFs.entry.envAt k (g0R m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq hb0
  have hnwo : NoWrap (reg st1.data .rdi) 24 := by unfold NoWrap; omega
  have hscr : ∀ a, scratch st1.data Sf a → InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a := by
    intro a ha
    unfold scratch at ha
    rw [hrsp] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [hlo]; omega), hlo]
    omega
  have hPost : ∀ (tagv a : BitVec 64) (d : MachineState), d.pc = Host.addrOf (k + 19) →
      rspOf d.data = rspOf st1.data + 8#64 → FinishGrowFs.FgPostFs rt True Sf 1 σ0 st1.data d.data →
      word d.data.dmem (reg st1.data .rdi) = tagv →
      (tagv = 1#64 → word d.data.dmem (reg st1.data .rdi + 8#64) = a) →
      ∃ g', At2 k m0 48 (OutR σ0 S 1 h m0) NoH ReserveFs.post (PostQW rt σ0 S 1 h m0 tagv a) g' d
        (rtRel (RlsR σ0 1 h)) := by
    intro tagv a d hpc2 hsp2 hq ht ha
    refine ⟨_, At2.call_result
      (Qc := fun m m' => FinishGrowFs.FgPostFs rt True Sf 1 σ0 m m' ∧ word m'.dmem (reg m .rdi) = tagv ∧
        (tagv = 1#64 → word m'.dmem (reg m .rdi + 8#64) = a))
      hA.toRel hm rfl (σ := [(20, ncapFsS)]) (res := [])
      (resM := [(0, 8, 21), (0, 16, 22)]) (p := 2) (lim := [(0, 0, 48)]) (clim := [(0, 8, 32)])
      (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block 1) a ∨
        (st1.data.dmem.get? a).isNone)
      (by decide +kernel) hpc2 hsp2 ⟨hq, ht, ha⟩ ?_⟩
    intro st2 ⟨⟨hdf2, σ1, hpost, hown1, hres⟩, hxt, hxa⟩
    have hg20 : gC [(20, ncapFsS)] [] [(0, 8, 21), (0, 16, 22)] (ReserveFs.entry.envAt k (g0R m0) m0) st2.data 20 =
        ncapFsS.eval (ReserveFs.entry.envAt k (g0R m0) m0) := rfl
    have hg21 : gC [(20, ncapFsS)] [] [(0, 8, 21), (0, 16, 22)] (ReserveFs.entry.envAt k (g0R m0) m0) st2.data 21 =
        word st2.data.dmem (reg st1.data .rdi) := by
      show word _ ((ReserveFs.entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 8) = _
      rw [hbase0, hrdi1]
    have hg22 : gC [(20, ncapFsS)] [] [(0, 8, 21), (0, 16, 22)] (ReserveFs.entry.envAt k (g0R m0) m0) st2.data 22 =
        word st2.data.dmem (reg st1.data .rdi + 8#64) := by
      show word _ ((ReserveFs.entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 16) = _
      rw [hbase0, hrdi1, addr_add]
    have hentR : ∀ r b n, (ReserveFs.entry.envAt k (g0R m0) m0).regions[r]? = some (b, n) →
        ∀ i < n, EntR σ0 S 1 h m0 (b + BitVec.ofNat 64 i) :=
      fun r b n hr i hi => (regions_entR hpre hS48 hreg hr).2 i hi
    refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
        hpost.keepGive.map_rt (f := fun R a => (σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block 1) a ∨
          (st1.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a)) fun a ha => ha.elim (fun ho => ⟨.inl ho, .inl (.inl ho)⟩)
          fun ho => ⟨.inr (.inr (.inl (hold1 ▸ ho))), .inl (.inr (hold1 ▸ ho))⟩, hpost.regs⟩,
      (fun c hc => by cases hc), fresh2_none (by decide : ReserveFs.post.rs.length ≤ 2),
      (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a hh => .inl (covered_all (ex := exOf [] [(0, 8, 21), (0, 16, 22)]) (gC_gok _ _ _ _ _)
        (by decide +kernel) (hh.elim id False.elim)), ?_⟩
    · -- the callee's footprint
      rcases ha with ha | ha | ha | ha
      · exact .inr (.inl (.inl ha))
      · exact .inr (.inl (.inr (.inl ha)))
      · rcases ha with ha | ha
        · refine .inl ⟨(0, 8, 32), List.mem_singleton_self _, _, 56, hb0, ?_, ?_⟩ <;>
          · rw [inRange_nat hnwo, hout] at ha
            simp only
            rw [h48]
            omega
        · exact .inr (.inl (.inr (.inr (.inl (hold1 ▸ ha)))))
      · exact .inr (.inl (.inr (.inr (.inr ha))))
    · rcases ha with ha | ha | ha | ha
      · exact .inl (.inl ha)
      · exact .inl (.inr (.inl (hscr a ha)))
      · exact .inl (.inr (.inr ha))
      · exact .inr (unm_of_kept hk1 ha)
    · have he := hentR r b n hr i hi
      rcases ha with ha | ha | ha | ha
      · exact he.2 (.inl ha)
      · exact he.2 (.inr (.inl (hscr _ ha)))
      · exact he.2 (.inr (.inr ha))
      · have := hk1 _ he.1
        rw [Option.isNone_iff_eq_none.mp ha] at this
        cases this
    · -- `PostQ`
      have hn1' : (g0R m0 3).toNat + (g0R m0 4).toNat ≤
          (ncapFsS.eval (ReserveFs.entry.envAt k (g0R m0) m0)).toNat := hn1
      rw [hg4, hg3] at hn1'
      refine ⟨?_, by rw [hg21]; exact hxt, fun h1 => by rw [hg22]; exact hxa h1⟩
      have hclP : (ReserveFs.entry.envAt k (g0R m0) m0).load 1 0 8 = h.cap := by
        rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
      have hnb' : FinishGrow.nbOf 1 st1.data = 1 * (ncapFsS.eval (ReserveFs.entry.envAt k (g0R m0) m0)).toNat := by
        unfold FinishGrow.nbOf; rw [hrcx1]
      have hle := ncapFs_le (env := ReserveFs.entry.envAt k (g0R m0) m0)
      rw [hclP, show (ReserveFs.entry.envAt k (g0R m0) m0).vars 3 = reg m0 .rdx from hg3,
        show (ReserveFs.entry.envAt k (g0R m0) m0).vars 4 = reg m0 .rsi from hg4] at hle
      refine ⟨hdf2, by rw [hg20]; omega, by rw [hg20]; exact hn8,
        by rw [hg20]; exact Nat.mul_le_mul_left _ hle, ?_⟩
      rw [hg21, hg22, hg20]
      rcases hres with ⟨hw, -, -, hcnd⟩ | ⟨hw0, hb, hq, hH, hby, hlv, hhk⟩
      · rw [hnb'] at hcnd
        exact .inl ⟨hw, hcnd⟩
      have hhk2 : HoleKept m0 st2.data :=
        (HoleKept.of_sameOutside hso1 fun a hin => (stack_okR hpre (by have := (hfr a hin).1; omega)
          (by have := (hfr a hin).2; omega)).1).trans hhk
      rw [hnb'] at hb hH hby hlv
      rw [hold1] at hH hlv
      rw [hhdr] at hby
      refine .inr ⟨hw0, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, hhk2, hb, hq,
        ⟨hH.1, hH.2.1, fun i hi => ?_⟩, ?_, hlv⟩
      · rcases hown1 a ha with h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl (unm_of_kept hk1 h1))
        · exact .inr (.inr (hold1 ▸ h1))
      · obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
        have h1' : σ0.own (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
            Unm m0 (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
            InRegions (h.block 1) (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) :=
          h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr h)
        refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h), h2,
          fun hs => ?_⟩
        unfold scratchRet at hs
        rw [inRange_iff (by rw [hlo]; omega), hlo] at hs
        obtain ⟨hm0, ho0, hr0⟩ := stack_okR hpre
          (a := word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) (by omega) (by omega)
        rcases h1' with h1' | h1' | h1'
        · exact ho0 h1'
        · unfold Unm at h1'; rw [Option.isNone_iff_eq_none.mp h1'] at hm0; cases hm0
        · exact hr0 h1'
      · -- the old block's first bytes
        have hlen := hpre.2.2.2.1
        refine bytesAt_prefix (K := min (1 * h.cap.toNat)
          (1 * (ncapFsS.eval (ReserveFs.entry.envAt k (g0R m0) m0)).toNat))
          (Nat.le_min.mpr ⟨Nat.mul_le_mul_left _ hlen, Nat.mul_le_mul_left _ (by omega)⟩) ?_
        rw [FinishGrow.bytesOf_congr (d := m0.dmem) (d' := st1.data.dmem) fun i hi => ?_] at hby
        · exact hby
        · have hcap : h.cap ≠ 0 := by
            intro h0; rw [h0] at hi; simp at hi
          refine hso1 _ fun hin => ?_
          have hfr' := hfr _ hin
          have hmem : (h.ptr, 1 * h.cap.toNat) ∈ h.block 1 := by
            unfold VecHdr.block
            split
            · exact absurd ‹_› hcap
            · exact List.mem_singleton_self _
          exact (stack_okR hpre (a := h.ptr + BitVec.ofNat 64 i) (by omega) (by omega)).2.2
            ⟨_, hmem, by unfold InRange; rw [add_ofNat_sub]; omega⟩

  have hFin : ∀ (tagv a : BitVec 64) (d : MachineState), FinishGrowFs.Done rt True Sf 1 σ0 st1.data d →
      word d.data.dmem (reg st1.data .rdi) = tagv →
      (tagv = 1#64 → word d.data.dmem (reg st1.data .rdi + 8#64) = a) →
      Eventually (step1 Host.exe) (fun s => (tagv = 1#64 ∧ StopAt a s) ∨
        (tagv ≠ 1#64 ∧ ResReturn rt S σ0 h m0 s)) d := by
    intro tagv a d hd ht ha
    obtain ⟨hpc2, hsp2, hq⟩ := hd
    obtain ⟨g', hA2⟩ := hPost tagv a d (hpc2.trans hpc.2) hsp2 hq ht ha
    refine (post_stepW hp hpre hS48 hsize hA2).mono fun s hs => ?_
    have h21 : g' 21 = tagv := hA2.p.2.1
    rcases hs with ⟨h1, hstop⟩ | ⟨h1, hr⟩
    · have htag1 : tagv = 1#64 := h21.symm.trans h1
      refine .inl ⟨htag1, ?_⟩
      rw [← hA2.p.2.2 htag1]
      exact hstop
    · exact .inr ⟨fun h => h1 (h21.trans h), hr⟩
  have hbytes : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64 := by
    have h := cOvf_lt hov
    rw [show (ReserveFs.entry.envAt k (g0R m0) m0).vars 3 = reg m0 .rdx from hg3,
      show (ReserveFs.entry.envAt k (g0R m0) m0).vars 4 = reg m0 .rsi from hg4] at h
    omega
  have hcl : (ReserveFs.entry.envAt k (g0R m0) m0).load 1 0 8 = h.cap := by
    rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hn : (ncapFsS.eval (ReserveFs.entry.envAt k (g0R m0) m0)).toNat =
      newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat := by
    have h' := ncapFs_eq hov (by rw [hcl]; exact cap_lt hpre)
    rw [hcl, show (ReserveFs.entry.envAt k (g0R m0) m0).vars 3 = reg m0 .rdx from hg3,
      show (ReserveFs.entry.envAt k (g0R m0) m0).vars 4 = reg m0 .rsi from hg4] at h'
    exact h'
  have hrcxN : reg st1.data .rcx =
      BitVec.ofNat 64 (newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat) := by
    rw [hrcx1, ← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrcxT : (reg st1.data .rcx).toNat =
      newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat := by
    rw [hrcx1]; exact hn
  have hlab : Kraken.label! FinishGrowFs.fgSym = Host.addrOf kf := hpf.label (j := 0) rfl
  have hpcfg : st1.pc = Host.addrOf kf := hpc.1.trans hlab
  refine .done st1 ?_
  by_cases hbig : 2 ^ 63 ≤ newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat
  · refine .inr (.inl ⟨hbytes, hbig, ⟨hpcfg, hrcxN, hpc.2⟩, ?_⟩)
    refine (eventually_at hpcfg (fg_stop hpf hmal hre hSf hFg)).bind fun d hd => ?_
    rcases hd with ⟨-, hD⟩ | ⟨hlt, -⟩
    · obtain ⟨hDone, hw, hw8⟩ := hD
      exact (hFin 1#64 0#64 d hDone hw (fun _ => hw8)).mono fun s hs =>
        hs.elim (fun h => h.2) (fun h => absurd rfl h.1)
    · exfalso
      omega
  · refine .inr (.inr ⟨hbytes, by omega, ⟨hpcfg, hrcxN, hpc.2⟩, ?_⟩)
    refine (eventually_at hpcfg (fg_stop hpf hmal hre hSf hFg)).bind fun e he => ?_
    rcases he with ⟨hge, -⟩ | ⟨-, hent, hret⟩
    · exfalso
      omega
    · refine .done e ⟨hent, hret.bind fun r hr => ?_⟩
      obtain ⟨hpcr, hspr, hc2⟩ := hr
      refine .done r ⟨hpcr, hspr, ?_⟩
      rcases hc2 with ⟨h0, hE⟩ | ⟨h0, hE⟩
      · exact .inl ⟨h0, hE.bind fun d hd => by
          obtain ⟨hDone, hw, hw8⟩ := hd
          exact (hFin 1#64 1#64 d hDone hw (fun _ => hw8)).mono fun s hs =>
            hs.elim (fun h => h.2) (fun h => absurd rfl h.1)⟩
      · exact .inr ⟨h0, hE.bind fun d hd => by
          obtain ⟨hDone, hw⟩ := hd
          exact (hFin 0#64 0#64 d hDone hw (fun h => absurd h (by decide))).mono fun s hs =>
            hs.elim (fun h => absurd h.1 (by decide)) (fun h => h.2)⟩

/-- **`do_reserve_and_handle` of `fiat_shamir_prover`: its stops by the inputs**, on the run, from
the allocator's contracts (no determinism of the allocator). `bytes = len + additional` and
`n = max 8 (max (len + additional) (2 * cap))`. The pinned function has no branch without growth:
it always computes the new capacity and calls `finish_grow`. -/
theorem reserve_stop {kr : Nat} (hp : NativeRustcX64.Placed code kr)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S)
    (hpre : ReservePreFor 1 1 false rt S σ0 h m0) :
    (2 ^ 64 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat →
      Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (kr + 28) ∧
        Eventually (step1 Host.exe) (StopAt 0#64) s) ⟨m0, Host.addrOf kr⟩) ∧
    ((reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64 →
      2 ^ 63 ≤ newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat →
      Eventually (step1 Host.exe) (fun s =>
        AtFg kr kf (newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat) s ∧
          Eventually (step1 Host.exe) (StopAt 0#64) s) ⟨m0, Host.addrOf kr⟩) ∧
    ((reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64 →
      newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat < 2 ^ 63 →
      Eventually (step1 Host.exe) (fun s =>
        AtFg kr kf (newCapOf (reg m0 .rsi).toNat h.cap.toNat (reg m0 .rdx).toNat) s ∧
          Refusal kf rt S σ0 h m0 s) ⟨m0, Host.addrOf kr⟩) := by
  have H := reserve_entryW (Sf := Sr + 32) hp hpf hmal hre (Nat.le_refl _) (by omega) hpre
  refine ⟨fun hb => H.mono fun s hs => ?_, fun hb hn => H.mono fun s hs => ?_,
    fun hb hn => H.mono fun s hs => ?_⟩
  · rcases hs with ⟨-, h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · omega
    · omega
  · rcases hs with ⟨h1, -⟩ | ⟨-, -, h3, h4⟩ | ⟨-, h2, -⟩
    · omega
    · exact ⟨h3, h4⟩
    · omega
  · rcases hs with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, -, h3, h4⟩
    · omega
    · omega
    · exact ⟨h3, h4⟩

end

end

end ProverAsm.Runtime.X64.ReserveStop
