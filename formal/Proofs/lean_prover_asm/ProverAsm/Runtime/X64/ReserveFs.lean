module

public import ProverAsm.Runtime.X64.Reserve
public meta import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.FinishGrowFs
public import Bridge.ProverAsm.Statement.TranscriptTier.Reserve
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Runtime.X64.FailStop
import Elf.X64.Sym.Cfg.RtPost
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
import ProverAsm.Runtime.X64.CallRuleTac
import ProverAsm.Runtime.X64.Reach

/-!
# `do_reserve_and_handle` of `fiat_shamir_prover`, by its cuts

The copy of `RawVecInner::reserve::do_reserve_and_handle` in `fiat_shamir_prover` (`reserveSym`),
for `Vec<u8>`: as `lean_vm_core`'s (`Reserve.lean`, whose frame lemmas it uses) with the least
capacity 8 in its code and no alignment or size argument, calling its own `finish_grow`
(`FinishGrowFs.lean`). `reserve_fs_spec` proves the transcript's `ReserveSpec`.

`reserve_grow_spec` says more of the stop: a call on a full `Vec` with a new length below `2^62` stops only at a failed
allocation (`ReserveGrowSpec`, `AllocStopIf`), not at a capacity overflow.
-/

namespace ProverAsm.Runtime.X64.ReserveFs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.ReserveFiatShamir

set_option Elab.async false

public section

@[expose] public section

def entry : Cut2 := Cut2.entry 48 [(5, 16)] [] [] 19

def ovf : Cut2 where
  i := 28
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 8)]
  words := Reserve.frameWords
  dirty := [(0, 0, 48)]
  ret := 31

def post : Cut2 where
  i := 19
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 20), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r15, .var 15)]
  words := Reserve.frameWords ++ [⟨0, 8, 8, .var 21⟩, ⟨0, 16, 8, .var 22⟩]
  dirty := [(0, 0, 48)]
  ret := 35

sym_walk wEntry := run code (jumpTable code) [28] entry.i entry.S
sym_walk wOvf := run code (jumpTable code) [] ovf.i ovf.S
sym_walk wPost := run code (jumpTable code) [] post.i post.S

end

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Contract.Commit.Room (Weaker MallocTo ReallocTo MallocVia ReallocVia)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of NoH bytesOf_congr)
open ProverAsm.Runtime.X64.Reserve (OutR EntR RlsR frameR pre_parts stack_okR frame_factsR cut_regionsR
  regions_entR okq inLim_entR not_entR RtAtR bytesAt_prefix apart_of wordAt_at load_wordAt
  inLim_frame rtpre_calleeR inLim_outR entry_atR g0R sumS dblS m1S max_ite ult_eq cOvf
  not_got_stackR frame_not_got raw_not_got)

/-! ## The new capacity -/

@[expose] public section

/-- The new capacity: the larger of `len + additional` and twice the capacity, at least 8. -/
def ncapFsS : Sym := .ite (.not (.cmp .ult .W64 m1S (.lit 9))) m1S (.lit 8)

end

/-- **The new capacity** is at least `len + additional` (which does not overflow) and 8. -/
theorem ncapFs_spec [Host] {env : Env} (hov : cOvf.eval env = false) :
    (env.vars 3).toNat + (env.vars 4).toNat ≤ (ncapFsS.eval env).toNat ∧
      8 ≤ (ncapFsS.eval env).toNat := by
  have hs : (sumS.eval env).toNat = (env.vars 3).toNat + (env.vars 4).toNat := by
    simp only [cOvf, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      bne_eq_false_iff_eq, BitVec.unsigned] at hov
    simp only [sumS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    have := BitVec.toNat_add (env.vars 3) (env.vars 4)
    omega
  have e1 : m1S.eval env = if (!(sumS.eval env).ult (dblS.eval env) &&
      !(sumS.eval env) == (dblS.eval env)) = true then sumS.eval env else dblS.eval env := by
    simp only [m1S, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have e2 : ncapFsS.eval env = if (!(m1S.eval env).ult (BitVec.ofNat 64 9)) = true then m1S.eval env
      else BitVec.ofNat 64 8 := by
    simp only [ncapFsS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have hm := max_ite (sumS.eval env) (dblS.eval env)
  rw [← e1] at hm
  rw [e2, ult_eq]
  by_cases h9 : (m1S.eval env).toNat < 9
  · have : (BitVec.ofNat 64 9).toNat = 9 := rfl
    have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
    simp only [this, h9, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, h8]
    omega
  · have : (BitVec.ofNat 64 9).toNat = 9 := rfl
    simp only [this, h9, decide_false, Bool.not_false, ite_true]
    omega

/-- **The new capacity is at most `newCap`'s** (the word at region 1 the capacity). -/
theorem ncapFs_le [Host] {env : Env} :
    (ncapFsS.eval env).toNat ≤ Reserve.newCap (env.vars 4).toNat (env.vars 3).toNat (env.load 1 0 8).toNat 1 := by
  have e1 : m1S.eval env = if (!(sumS.eval env).ult (dblS.eval env) &&
      !(sumS.eval env) == (dblS.eval env)) = true then sumS.eval env else dblS.eval env := by
    simp only [m1S, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have e2 : ncapFsS.eval env = if (!(m1S.eval env).ult (BitVec.ofNat 64 9)) = true then m1S.eval env
      else BitVec.ofNat 64 8 := by
    simp only [ncapFsS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have hs : (sumS.eval env).toNat ≤ (env.vars 3).toNat + (env.vars 4).toNat := by
    simp only [sumS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add]
    exact Nat.mod_le _ _
  have hd : (dblS.eval env).toNat ≤ 2 * (env.load 1 0 8).toNat := by
    simp only [dblS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add]
    have := Nat.mod_le ((env.load 1 0 8).toNat + (env.load 1 0 8).toNat) (2 ^ 64)
    omega
  have hcases : ncapFsS.eval env = BitVec.ofNat 64 8 ∨ ncapFsS.eval env = sumS.eval env ∨
      ncapFsS.eval env = dblS.eval env := by
    rw [e2]
    split
    · rw [e1]
      split
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · exact .inl rfl
  have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
  simp only [Reserve.newCap, ite_true]
  rcases hcases with h | h | h <;> rw [h] <;> omega

@[expose] public section

/-- **`do_reserve_and_handle` for bytes from the runtime `rt` to `rt'`**, at the state `σ`, for the `Vec` `h` with
`len` bytes in use and `add` bytes more: it returns grown (`ReservePostFor`) to a capacity that meets `B`, or stops as
`Stp` says. -/
def ReserveIn [Host] (Stp : MachineState → Prop) (B : Nat → Prop) (rt rt' : Runtime) (S : Nat) (σ : RtState)
    (h : VecHdr) (len add : Nat) : Prop :=
  ∀ m, ReservePreFor 1 1 false rt S σ h m → (reg m .rsi).toNat = len → (reg m .rdx).toNat = add →
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      GrownPost 1 1 rt' S σ h (fun c ↦ (reg m .rsi).toNat + (reg m .rdx).toNat ≤ c ∧ B c) (reg m .rsi).toNat m
        st.data) ∨ Stp st) ⟨m, Kraken.label! reserveSym⟩

theorem ReserveIn.run [Host] {Stp : MachineState → Prop} {B : Nat → Prop} {rt rt' : Runtime} {S : Nat} {σ : RtState}
    {h : VecHdr} {len add : Nat} (hR : ReserveIn Stp B rt rt' S σ h len add) (m : MachineData)
    (h1 : ReservePreFor 1 1 false rt S σ h m) (h2 : (reg m .rsi).toNat = len) (h3 : (reg m .rdx).toNat = add) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ReservePostFor 1 1 rt' S σ h m st.data) ∨ Stp st) ⟨m, Kraken.label! reserveSym⟩ :=
  (hR m h1 h2 h3).mono fun _ hs => hs.imp_left fun ⟨a, b, σ', h', c1, c2, c3, c⟩ => ⟨a, b, σ', h', c1, c2, c3.1, c⟩

/-- **`do_reserve_and_handle` for a `Vec<u8>`, with its stops**: it returns as `ReserveSpec` says, or stops. The stop is
a failed allocation when a condition `c` holds that gives `len + additional` above the capacity and below `2^62`. -/
def ReserveStop [Host] (c : Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h m, ReservePreFor 1 1 false rt S σ h m →
    (c → h.cap.toNat < (reg m .rsi).toNat + (reg m .rdx).toNat ∧ (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 62) →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ReservePostFor 1 1 rt S σ h m st.data) ∨ AllocStopIf c st) ⟨m, Kraken.label! reserveSym⟩

/-- `ReserveSpec` is the case with no condition. -/
theorem ReserveStop.of_spec [Host] {rt : Runtime} {S : Nat} (h : ReserveSpec rt S) : ReserveStop False rt S := fun σ v m hm _ ↦
  (h σ v m hm).mono fun _ hs ↦ hs.imp_right fun hs ↦ .dead hs id

/-- `ReserveStop` for each condition. -/
def ReserveGrowSpec [Host] (rt : Runtime) (S : Nat) : Prop := ∀ c, ReserveStop c rt S

/-- **A full `Vec<u8>` grows, or the run stops as `Stp` says**, for a new length below `2^62`. -/
def ReserveFull [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h m, ReservePreFor 1 1 false rt S σ h m → h.cap.toNat < (reg m .rsi).toNat + (reg m .rdx).toNat →
    (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 62 → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ReservePostFor 1 1 rt S σ h m st.data) ∨ Stp st) ⟨m, Kraken.label! reserveSym⟩

theorem ReserveGrowSpec.full [Host] {rt : Runtime} {S : Nat} (h : ReserveGrowSpec rt S) : ReserveFull AllocStop rt S := fun σ v m hm h1 h2 =>
  (h True σ v m hm fun _ => ⟨h1, h2⟩).mono fun _ hs => hs.imp_right fun hs => hs.2 trivial

/-- **Why `do_reserve_and_handle` stops**: a failed allocation, or a `Vec` of `2^63` bytes or more. -/
def GrowStop [Host] (Full : Prop) (N : Nat) (st : MachineState) : Prop :=
  AtStop st ∧ ((Full ∧ FailStop st) ∨ 2 ^ 63 ≤ N)

end

/-- At most `r` bytes free (`cmpq $r; jbe`), by the capacity and the length. -/
theorem full_of {cap len : BitVec 64} {n r : Nat} (hle : len.toNat ≤ cap.toNat) (hn : len.toNat = n)
    (h : (cap - len).toNat < r ∨ cap - len = BitVec.ofNat 64 r) : cap.toNat < n + r + 1 := by
  have hs : (cap - len).toNat = cap.toNat - len.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle)]
  rcases h with h | h
  · omega
  · have h3 : (cap - len).toNat ≤ r := by
      rw [h, BitVec.toNat_ofNat]
      exact Nat.mod_le _ _
    omega

/-! ## The proof -/

section
variable [Host] {k : Nat} {rt rt' : Runtime} {Full : Prop} {S Sf size : Nat} {σ0 : RtState} {h : VecHdr}
  {m0 : MachineData}

/-- After `finish_grow`: the new capacity (ghost 20), at most `newCap`; the tag (ghost 21) is `1`, for a capacity of
`2^63` or more or a failed allocation (ghost 22 not `0`), or `0` and the pointer (ghost 22) the new block. -/
@[expose] def PostQFs (rt : Runtime) (Full : Prop) (σ0 : RtState) (S size : Nat) (h : VecHdr) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ (g 20).toNat ∧ 8 ≤ (g 20).toNat ∧
    size * (g 20).toNat ≤ size * Reserve.newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat 1 ∧
    ((g 21 = 1#64 ∧ (2 ^ 63 ≤ size * (g 20).toNat ∨ (Full ∧ g 22 ≠ 0 ∧ Host.refuses))) ∨ (g 21 = 0#64 ∧
      ∃ σ1, RtAtR rt σ0 size h m0 σ1 d ∧ HoleKept m0 d ∧
      size * (g 20).toNat < 2 ^ 63 ∧ g 22 ≠ 0 ∧
      Handed S σ0 σ1 (InRegions (h.block size)) m0 d (g 22) (size * (g 20).toNat) ∧
      BytesAt d.dmem (g 22) (NativeRustcX64.bytesOf m0.dmem h.ptr (size * (reg m0 .rsi).toNat)) ∧
      σ1.live = (g 22, size * (g 20).toNat) :: (h.block size).foldl List.erase σ0.live))

/-- **The entry's walk**: `len + additional` overflows (`ovf`), or the call of `finish_grow`, from the runtime
`rt` to `rt'`. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) {F Stp : MachineState → Prop} (hfg : FinishGrowFs.FgSpecVia rt rt' F Stp Sf size
      (size * Reserve.newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat 1)) (hS : Sf + 48 ≤ S)
    (hsize : 0 < size) (hpre : ReservePreFor size 1 false rt S σ0 h m0) :
    Eventually (step1 Host.exe) (fun st' =>
      ((2 ^ 64 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ∧
        ∃ g', At2 k m0 48 (OutR σ0 S size h m0) NoH ovf (fun _ _ => True) g' st') ∨
      (∃ g', At2 k m0 48 (OutR σ0 S size h m0) NoH post (fun g d => PostQFs rt' (F ⟨d, Host.addrOf (k + 19)⟩) σ0 S size h m0 g d) g' st' (rtRel
        (RlsR σ0 size h)))) ∨ Stp st')
      ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hA : At2 k m0 48 (OutR σ0 S size h m0) NoH entry (fun _ d => d.df = false) (g0R m0)
      ⟨m0, Host.addrOf k⟩ := entry_atR (k := k) hpre hS48
  obtain ⟨hS1, hS0, hnwa, hapa, holdp, -⟩ := pre_parts hpre
  have hg4 : g0R m0 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hg3 : g0R m0 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hreg : (entry.envAt k (g0R m0) m0).regions = frameR m0 :=
    cut_regionsR (c := entry) rfl hA.fixed
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  refine At2.walk hp hA (cuts := [28]) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h64 : 2 ^ 64 ≤ (g0R m0 3).toNat + (g0R m0 4).toNat := Reserve.cOvf_carry hc.1
    rw [hg3, hg4] at h64
    exact .done _ (.inl (.inl ⟨by omega, _, hA.next (B := ovf) hm hpc (σ := []) (p := 2) (lim := [(0, 0, 48)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 48)]) (fun _ _ => rfl)
        (by decide +kernel) (h.elim id False.elim))) trivial⟩))
  intro st1 ⟨hm, hc, hpc⟩
  have hov : cOvf.eval (entry.envAt k (g0R m0) m0) = false := hc.1
  obtain ⟨hn1, hn8⟩ := ncapFs_spec hov
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hb1 : (entry.envAt k (g0R m0) m0).base 1 = reg m0 .rdi :=
    Env.base_eq (env := entry.envAt k (g0R m0) m0) (n := 16) (by rw [hreg]; rfl)
  have hraw := hpre.2.2.1
  have hrsi1 : reg st1.data .rsi = h.cap := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi (.load 1 0 8) rfl]
    show (entry.envAt k (g0R m0) m0).load 1 0 8 = _
    rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hrdx1 : reg st1.data .rdx = h.ptr := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx (.load 1 8 8) rfl]
    show (entry.envAt k (g0R m0) m0).load 1 8 8 = _
    rw [load_wordAt (by rw [hb1]; exact hraw.2), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdi1 : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 0 8) rfl]
    show (entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (env := entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    rfl
  have hout : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 40 := by
    rw [hrdi1, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
    omega
  have hrcx1 : reg st1.data .rcx = ncapFsS.eval (entry.envAt k (g0R m0) m0) := hm.regs .rcx ncapFsS rfl
  have hhdr : FinishGrow.hdr st1.data = h := by
    cases h; simp only [FinishGrow.hdr, hrsi1, hrdx1]
  have hold1 : FinishGrow.old size st1.data = h.block size := by
    unfold FinishGrow.old; rw [hhdr]
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
  have hfr : ∀ a, InLim (entry.envAt k (g0R m0) m0) [(0, 0, 48)] a →
      (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat :=
    fun a hin => inLim_frame (by omega) hreg hin
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
    hso1 a fun hin => (stack_okR hpre (by have := (hfr a hin).1; omega)
      (by have := (hfr a hin).2; omega)).2.1 ha
  have hPc := rtpre_calleeR hpre hS hrsp hk1 hinv
    (ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.2.1.2.2.2.2.1 hso1
      (frame_not_got hpre hS48 hreg))
  -- the size of the new block
  have hcapE : (entry.envAt k (g0R m0) m0).load 1 0 8 = h.cap := by
    rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hncl : (ncapFsS.eval (entry.envAt k (g0R m0) m0)).toNat ≤
      Reserve.newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat 1 := by
    have hl : _ ≤ Reserve.newCap (g0R m0 4).toNat (g0R m0 3).toNat _ 1 := ncapFs_le (env := entry.envAt k (g0R m0) m0)
    rwa [hg4, hg3, hcapE] at hl
  have hnb : 0 < FinishGrow.nbOf size st1.data := by
    unfold FinishGrow.nbOf
    rw [hrcx1]
    exact Nat.mul_pos hsize (by omega)
  have hFg : FinishGrowFs.FgPreFs rt Sf size σ0 st1.data := by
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
  have hb0 : (entry.envAt k (g0R m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [hreg]; rfl
  have hbase0 : (entry.envAt k (g0R m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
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
  refine Eventually.mono (At2.callS (Stp := Stp) (Pc := fun m => FinishGrowFs.FgPreFs rt Sf size σ0 m ∧ FinishGrow.nbOf size m ≤
      size * Reserve.newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat 1)
    (Qc := fun m m' => FinishGrowFs.FgPostFs rt' (F ⟨m', retOf m⟩) Sf size σ0 m m') hA.toRel hm hpc (fun m hm => hfg σ0 m hm)
    ⟨hFg, by unfold FinishGrow.nbOf; rw [hrcx1]; exact Nat.mul_le_mul_left _ hncl⟩ rfl (σ := [(20, ncapFsS)])
      (res := [])
    (resM := [(0, 8, 21), (0, 16, 22)]) (p := 2) (lim := [(0, 0, 48)]) (clim := [(0, 8, 32)])
    (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block size) a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => h.imp_left fun h => .inr ⟨_, h⟩
  intro st2 ⟨hdf2, σ1, hpost, hown1, hres⟩
  have hg20 : gC [(20, ncapFsS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 20 =
      ncapFsS.eval (entry.envAt k (g0R m0) m0) := rfl
  have hg21 : gC [(20, ncapFsS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 21 =
      word st2.data.dmem (reg st1.data .rdi) := by
    show word _ ((entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 8) = _
    rw [hbase0, hrdi1]
  have hg22 : gC [(20, ncapFsS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 22 =
      word st2.data.dmem (reg st1.data .rdi + 8#64) := by
    show word _ ((entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 16) = _
    rw [hbase0, hrdi1, addr_add]
  have hentR : ∀ r b n, (entry.envAt k (g0R m0) m0).regions[r]? = some (b, n) →
      ∀ i < n, EntR σ0 S size h m0 (b + BitVec.ofNat 64 i) :=
    fun r b n hr i hi => (regions_entR hpre hS48 hreg hr).2 i hi
  refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
      hpost.keepGive.map_rt (f := fun R a => (σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block size) a ∨
        (st1.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a)) fun a ha => ha.elim (fun ho => ⟨.inl ho, .inl (.inl ho)⟩)
        fun ho => ⟨.inr (.inr (.inl (hold1 ▸ ho))), .inl (.inr (hold1 ▸ ho))⟩, hpost.regs⟩,
    (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 2),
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
        (ncapFsS.eval (entry.envAt k (g0R m0) m0)).toNat := hn1
    rw [hg4, hg3] at hn1'
    refine ⟨hdf2, by rw [hg20]; omega, by rw [hg20]; exact hn8,
      by rw [hg20]; exact Nat.mul_le_mul_left _ hncl, ?_⟩
    rw [hg21, hg22, hg20]
    rcases hres with ⟨hw, -, -, hwhy⟩ | ⟨hw0, hb, hq, hH, hby, hlv, hhk⟩
    · refine .inl ⟨hw, ?_⟩
      rw [hpc.2] at hwhy
      unfold FinishGrow.nbOf at hwhy
      rwa [hrcx1] at hwhy
    have hhk2 : HoleKept m0 st2.data :=
      (HoleKept.of_sameOutside hso1 fun a hin => (stack_okR hpre (by have := (hfr a hin).1; omega)
        (by have := (hfr a hin).2; omega)).1).trans hhk
    have hnb' : FinishGrow.nbOf size st1.data = size * (ncapFsS.eval (entry.envAt k (g0R m0) m0)).toNat := by
      unfold FinishGrow.nbOf; rw [hrcx1]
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
          InRegions (h.block size) (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) :=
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
      refine bytesAt_prefix (K := min (size * h.cap.toNat)
        (size * (ncapFsS.eval (entry.envAt k (g0R m0) m0)).toNat))
        (Nat.le_min.mpr ⟨Nat.mul_le_mul_left _ hlen, Nat.mul_le_mul_left _ (by omega)⟩) ?_
      rw [FinishGrow.bytesOf_congr (d := m0.dmem) (d' := st1.data.dmem) fun i hi => ?_] at hby
      · exact hby
      · have hcap : h.cap ≠ 0 := by
          intro h0; rw [h0] at hi; simp at hi
        refine hso1 _ fun hin => ?_
        have hfr' := hfr _ hin
        have hmem : (h.ptr, size * h.cap.toNat) ∈ h.block size := by
          unfold VecHdr.block
          split
          · exact absurd ‹_› hcap
          · exact List.mem_singleton_self _
        exact (stack_okR hpre (a := h.ptr + BitVec.ofNat 64 i) (by omega) (by omega)).2.2
          ⟨_, hmem, by unfold InRange; rw [add_ofNat_sub]; omega⟩

/-- **After `finish_grow`**: its error stops at `handle_error`; else the `RawVecInner` takes the
new capacity and block, and the function returns. -/
theorem post_step (hp : NativeRustcX64.Placed code k) (hpre : ReservePreFor size 1 false rt S σ0 h m0)
    (hS48 : 48 ≤ S) (hsize : 0 < size) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH post (PostQFs rt Full σ0 S size h m0) g st (rtRel (RlsR σ0 size h))) :
    Eventually (step1 Host.exe) (fun st' => (st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ GrownPost size 1 rt S σ0 h (fun c => (reg m0 .rsi).toNat +
        (reg m0 .rdx).toNat ≤ c ∧
        size * c ≤ size * Reserve.newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat 1)
        (reg m0 .rsi).toNat m0 st'.data) ∨
      GrowStop Full (size * Reserve.newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat 1) st') st := by
  obtain ⟨hS1, hS0, hnwa, hapa, holdp, -⟩ := pre_parts hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hreg : (post.envAt k g st.data).regions = frameR m0 := cut_regionsR (c := post) rfl hA.fixed
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by rw [hreg]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- `finish_grow`'s error: `handle_error` with its first word (ghost 22) in RDI
    intro st' ⟨hm, hc, hpc⟩
    obtain ⟨-, -, -, hle, htag⟩ := hA.p
    have h21 : 2 ^ 63 ≤ size * (g 20).toNat ∨ (Full ∧ g 22 ≠ 0 ∧ Host.refuses) := by
      rcases htag with h | ⟨h0, -⟩
      · exact h.2
      · exfalso
        have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
            (post.envAt k g st.data) = true := hc.1
        have hv : (post.envAt k g st.data).vars 21 = 0#64 := h0
        simp only [SBool.eval, Sym.eval, hv] at hc1
        revert hc1
        decide
    refine .done _ (.inr ⟨⟨_, by simp [stopEntries], hpc.1⟩, h21.symm.imp (fun ⟨hF, h22, hr⟩ => ⟨hF, hpc.1, ?_, hr⟩)
      fun h => by omega⟩)
    rw [show reg st'.data .rdi = g 22 from hm.regs .rdi (.var 22) rfl]
    exact h22
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hdf, hn1, hn4, hle20, htag⟩ := hA.p
  have h21 : g 21 ≠ 1#64 := fun h1 => by
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        (post.envAt k g st.data) = false := hc.1
    have hv : (post.envAt k g st.data).vars 21 = 1#64 := h1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  obtain ⟨-, σ1, hrt, hhk, hb, hq, hH, hby, hlv⟩ := htag.resolve_left fun h => h21 h.1
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 16)]) (by decide +kernel)
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 16)]) (by decide +kernel)
  have hW : ∀ a, InLim (post.envAt k g st.data) [(1, 0, 16)] a → EntR σ0 S size h m0 a :=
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
  refine .done _ (.inl ⟨h1, h2, σ1, ⟨g 20, g 22⟩, ⟨saved_rt _ h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a ha => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, ⟨hw0, hw8⟩, ⟨by show _ ≤ (g 20).toNat; omega, hle20⟩,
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

/-- `len + additional` overflowed: `handle_error`. -/
theorem ovf_step (hp : NativeRustcX64.Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    {Q : MachineState → Prop}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH ovf (fun _ _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => Q st' ∨ AtStop st') st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wOvf ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st' ⟨hm, hc, hpc⟩
  exact .done _ (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))

end

/-- **`do_reserve_and_handle` of `fiat_shamir_prover` from the runtime `rt` to `rt'`**, given `finish_grow`'s contract
for a block of at most `newCap` bytes, with 48 bytes less of stack: the capacity grows to at most `newCap`. It stops
after a failed allocation, where its reason `F` holds of the stop, or if `newCap` is `2^63` or more, or at a stop `Stp` of a callee. -/
theorem reserve_inVia [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt rt' : Runtime} {F Stp : MachineState → Prop} {S Sf : Nat}
    (hw : Weaker rt rt') (hF : ∀ a b, F a → Reaches a b → F b) {σ0 : RtState} {h : VecHdr} {len add : Nat}
    (hfg : FinishGrowFs.FgSpecVia rt rt' F Stp Sf 1 (1 * Reserve.newCap len add h.cap.toNat 1)) (hS : Sf + 48 ≤ S) :
    ReserveIn (fun st => GrowStop (F st) (Reserve.newCap len add h.cap.toNat 1) st ∨ Stp st) (· ≤ Reserve.newCap len add h.cap.toNat 1) rt rt' S
      σ0 h len add := by
  rintro m0 hpre rfl rfl
  rw [show Kraken.label! reserveSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hfg hS Nat.one_pos hpre) fun st hst => ?_
  have hpre' : ReservePreFor 1 1 false rt' S σ0 h m0 := ⟨hpre.1, RtPre.weak hw hpre.2.1, hpre.2.2⟩
  rcases hst with (⟨hov, g, hA⟩ | ⟨g, hA⟩) | h
  · refine (ovf_step hp hA).mono fun _ hs => .inr (.inl ⟨hs.resolve_left id, .inr ?_⟩)
    unfold Reserve.newCap
    omega
  · have e : st = ⟨st.data, Host.addrOf (k + 19)⟩ := by rw [← show st.pc = Host.addrOf (k + 19) from hA.pc]
    have := post_step (Full := F st) hp hpre' (by omega) Nat.one_pos ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, by rw [e]; exact hA.p⟩
    simp only [Nat.one_mul] at this
    refine (eventually_reaches this).mono fun s ⟨hs, hr⟩ => hs.imp (fun hs => by simpa only [GrownPost, Nat.one_mul] using hs)
      fun hs => .inl ⟨hs.1, hs.2.imp_left fun ⟨a, b⟩ => ⟨hF _ _ a hr, b⟩⟩
  · exact .done _ (.inr (.inr h))

/-- **`do_reserve_and_handle` of `fiat_shamir_prover` from the runtime `rt` to `rt'`**, as `reserve_inVia`: it stops
only if the allocation fails, which only `Full` allows, or if `newCap` is `2^63` or more. -/
theorem reserve_in [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt rt' : Runtime} {Full : Prop} {S Sf : Nat}
    (hw : Weaker rt rt') {σ0 : RtState} {h : VecHdr} {len add : Nat}
    (hfg : FinishGrowFs.FgSpecTo rt rt' Full Sf 1 (1 * Reserve.newCap len add h.cap.toNat 1)) (hS : Sf + 48 ≤ S) :
    ReserveIn (GrowStop Full (Reserve.newCap len add h.cap.toNat 1)) (· ≤ Reserve.newCap len add h.cap.toNat 1) rt rt' S
      σ0 h len add := fun m h1 h2 h3 =>
  (reserve_inVia (F := fun _ => Full) (Stp := fun _ => False) hp hw (fun _ _ h _ => h) (fun σ m hm => (hfg σ m hm).mono fun _ => .inl) hS m h1 h2 h3).mono
    fun _ hs => hs.imp_right fun hs => hs.resolve_right id

/-- **`do_reserve_and_handle` from the allocator's contracts** for blocks of at most `newCap` bytes: `finish_grow`
takes 32 bytes of stack and the allocator `Sr`, `do_reserve_and_handle` 48 more. -/
theorem reserve_fs_in [Host] {k kf : Nat} (hp : NativeRustcX64.Placed code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt rt' : Runtime}
    {Full : Prop} {S Sr : Nat} (hw : Weaker rt rt') {σ0 : RtState} {h : VecHdr} {len add : Nat}
    (hmal : ∀ n, 0 < n → n ≤ Reserve.newCap len add h.cap.toNat 1 → MallocTo rt rt' Full Sr n)
    (hre : ∀ n, 0 < n → n ≤ Reserve.newCap len add h.cap.toNat 1 → ReallocTo rt rt' Full Sr n) (hS : Sr + 80 ≤ S) :
    ReserveIn (GrowStop Full (Reserve.newCap len add h.cap.toNat 1)) (· ≤ Reserve.newCap len add h.cap.toNat 1) rt rt' S
      σ0 h len add :=
  reserve_in hp hw (FinishGrowFs.fg_specTo hpf hw (S := Sr + 32) (by rwa [Nat.one_mul]) (by rwa [Nat.one_mul])
    (Nat.le_refl _)) (by omega)

/-- **`do_reserve_and_handle` of `fiat_shamir_prover` meets `ReserveSpecFor reserveSym 1 1
false`**, given `finish_grow`'s contract with 48 bytes less of stack. -/
theorem reserve_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sf : Nat}
    (hfg : FinishGrowFs.FgSpecFs rt Sf 1) (hS : Sf + 48 ≤ S) :
    ReserveSpecFor reserveSym 1 1 false rt S := fun _ _ _ hpre =>
  ((reserve_in hp (fun _ _ h => h) (hfg.to _) hS).run _ hpre rfl rfl).mono fun _ => Or.imp_right fun h => h.1

/-- `ReserveSpec` at each call, with no bound on the capacity. -/
theorem reserveIn_of [Host] {rt : Runtime} {S : Nat} (hR : ReserveSpec rt S) (σ : RtState) (h : VecHdr)
    (len add : Nat) : ReserveIn AtStop (fun _ => True) rt rt S σ h len add := fun m hm _ _ =>
  (hR σ h m hm).mono fun _ hs => hs.imp_left fun ⟨a, b, σ', h', c1, c2, c3, c⟩ =>
    ⟨a, b, σ', h', c1, c2, ⟨c3, trivial⟩, c⟩

/-- `ReserveGrowSpec` at each call on a full `Vec`, with no bound on the capacity. -/
theorem reserveIn_grow [Host] {rt : Runtime} {S : Nat} {c : Prop} (hR : ReserveStop c rt S) (σ : RtState) (h : VecHdr)
    {len add : Nat} (hc : c → h.cap.toNat < len + add ∧ len + add < 2 ^ 62) :
    ReserveIn (AllocStopIf c) (fun _ => True) rt rt S σ h len add := fun m hm e1 e2 =>
  (hR σ h m hm (by rw [e1, e2]; exact hc)).mono fun _ hs => hs.imp_left fun ⟨a, b, σ', h', c1, c2, c3, c⟩ =>
    ⟨a, b, σ', h', c1, c2, ⟨c3, trivial⟩, c⟩

/-- **A full `Vec<u8>` grows, or the allocation failed** (`ReserveGrowSpec`), from the allocator's contracts. The new
capacity is at most twice the new length, so it does not overflow. -/
theorem reserve_grow_spec [Host] {k kf : Nat} (hp : NativeRustcX64.Placed code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime}
    {S Sr : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    ReserveGrowSpec rt S := fun _ σ h m hpre hc =>
  ((reserve_fs_in (σ0 := σ) (h := h) (Full := True) hp hpf (fun _ _ h => h)
    (fun _ h0 _ => ProverAsm.Contract.Commit.Room.mallocTo_of hmal h0)
    (fun _ h0 _ => ProverAsm.Contract.Commit.Room.reallocTo_of hre h0) hS).run m hpre rfl rfl).mono
    fun _ hs => hs.imp_right fun hs => ⟨hs.1, fun h => hs.2.elim (fun hf => ⟨.inr ⟨hf.2.1, hf.2.2.1⟩, hf.2.2.2⟩) fun h2 => by
      obtain ⟨hcap, hlen⟩ := hc h
      unfold Reserve.newCap at h2
      split at h2 <;> omega⟩

/-- **`ReserveSpec`, the transcript's `do_reserve_and_handle`**, from the allocator's contracts:
`finish_grow` takes 32 bytes of stack and the allocator `Sr`, `do_reserve_and_handle` 48 more. -/
theorem reserve_fs_spec [Host] {k kf : Nat} (hp : NativeRustcX64.Placed code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime}
    {S Sr : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    ReserveSpec rt S :=
  reserve_spec hp (FinishGrowFs.fg_spec hpf hmal hre (S := Sr + 32) (Nat.le_refl _)) (by omega)

end

end ProverAsm.Runtime.X64.ReserveFs
