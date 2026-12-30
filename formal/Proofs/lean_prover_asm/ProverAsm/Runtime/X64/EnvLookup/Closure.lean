module

public import ProverAsm.Runtime.X64.RtFrame
public import ProverAsm.Runtime.X64.EnvLookup.Walks
import all ProverAsm.Runtime.X64.EnvLookup.Walks
import ProverAsm.Runtime.X64.Reserve
import ProverAsm.Heavy

/-!
# `getenv`'s closure at a variable that is not set

With `ENV_LOCK` free at the entry its word goes `0`, `1`, `0`: the first exchange succeeds and the release finds no waiter, so the run calls
neither `read_contended` nor `wake_writer_or_readers`. The C library's `getenv` returns `0` (`GetenvUnsetSpec`), so the run calls neither
`strlen` nor `malloc`, and the closure stores the tag "no value", `2 ^ 64 - 1`, at the start of its result. `closure_spec_at` is its contract
at any variable, `closure_spec` at `DBG_PROF`, from `GetenvDbgProfSpec`.

**Open**: `GetenvUnsetSpec` at a variable other than `DBG_PROF`. It is a premise about the process's environment.
-/

namespace ProverAsm.Runtime.X64.EnvLookup.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime.X64.FinishGrow (NoH)
open ProverX64V3Clmul.Runtime.Getenv0

set_option Elab.async false

@[expose] public section

/-- `std::sys::env::unix::getenv::{closure#0}`. -/
def label : Label := "_RNCNvNtNtNtCs8ZKwes1zzDd_3std3sys3env4unix6getenv0B9_"

/-- **The variable whose name and a zero byte are `ks` is not set**: the C library's `getenv` at these bytes returns `0`. The key is off the
runtime's memory and the call's stack. Memory changes on the scratch stack and in the runtime's memory only; the live blocks are the same, and
the hole is left alone. `GetenvDbgProfSpec` is the case of `DBG_PROF`. -/
def GetenvUnsetSpec [Host] (ks : List UInt8) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "getenv")
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ BytesAt m.dmem (reg m .rdi) ks ∧ NoWrap (reg m .rdi) ks.length ∧
      ∀ i < ks.length, ¬ σ.own (reg m .rdi + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i))
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
      m'.df = false ∧ reg m' .rax = 0)

/-- **The closure's entry**: `out` (RDI, 24 bytes), `ENV_LOCK`, free, and `getenv`'s GOT slot are pairwise apart blocks of the caller's or the
image's; at RSI the bytes `ks`, the variable's name and a zero byte, off the lock. -/
structure PreAt [Kraken.Labels] (ks : List UInt8) (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  rtp : RtPre rt S σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  out : OwnBlk S σ m (reg m .rdi, 24)
  outGot : GotApart (reg m .rdi) 24
  lock : OwnBlk S σ m (addrOf envLockLabel, 12)
  lockGot : GotApart (addrOf envLockLabel) 12
  free : WordAt m.dmem (addrOf envLockLabel) 4 0
  slot : OwnBlk S σ m (gotAddr "getenv", 8)
  bound : SlotBound m "getenv"
  outLock : Apart (reg m .rdi) 24 (addrOf envLockLabel) 12
  outSlot : Apart (reg m .rdi) 24 (gotAddr "getenv") 8
  lockSlot : Apart (addrOf envLockLabel) 12 (gotAddr "getenv") 8
  key : BytesAt m.dmem (reg m .rsi) ks
  keyNw : NoWrap (reg m .rsi) ks.length
  keyOff : ∀ i < ks.length, ¬ σ.own (reg m .rsi + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (reg m .rsi + BitVec.ofNat 64 i) ∧
    ¬ InRange (addrOf envLockLabel) 12 (reg m .rsi + BitVec.ofNat 64 i)

/-- The closure's entry at the key `DBG_PROF`. -/
abbrev Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop := PreAt (dbgProfKey ++ [0]) rt S σ m

/-- The blocks of the cuts. -/
def blks [Kraken.Labels] (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 24), (addrOf envLockLabel, 12), (gotAddr "getenv", 8)]

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m : MachineData) : Nat → BitVec 64 := entryG m 48 [(envLockLabel, 12), (gotLabel "getenv", 8)]

/-- After `getenv`: it returned `0`. -/
def PostP [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 20 = 0 ∧ ∃ σ, RtNow rt σ0 σ m d

end

public section

section
variable [Host] {rt : Runtime} {k S S0 : Nat} {σ : RtState} {m : MachineData} {ks : List UInt8}

theorem PreAt.regs (h : PreAt ks rt S σ m) (hS : 48 ≤ S) : RtRs S 48 σ m (frameL 48 m (blks m)) [3] := by
  refine .of h.rtp hS (fun b hb ↦ ?_) (fun r b hb hr ↦ ?_) ?_
  · simp only [blks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    exacts [h.out, h.lock, h.slot]
  · rcases r with _ | _ | _ | r <;> simp only [blks, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at hb <;> subst hb
    exacts [h.outGot, h.lockGot, absurd (by decide) hr]
  · simp only [blks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
      false_implies, implies_true]
    exact ⟨⟨h.outLock, h.outSlot⟩, h.lockSlot⟩

theorem entry_regions (m : MachineData) : entry.regions (g0 m) = frameL 48 m (blks m) := by
  show [(g0 m 17, 56), (g0 m 5, 24), (g0 m 18, 12), (g0 m 19, 8)] = _
  have h18 : g0 m 18 = addrOf envLockLabel := by unfold g0 entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  have h19 : g0 m 19 = gotAddr "getenv" := by unfold g0 entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl
  rw [h18, h19, g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m 48 17, 56), (fixedG m 48 Reg64.rdi.idx, 24), _, _] = _
  rw [fixedG_reg]
  rfl

theorem post_regions {Out : BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m 48 Out NoH post P g st rel) : post.regions g = frameL 48 m (blks m) := by
  have h18 := label_ghost hA (l := envLockLabel) (r := 2) (j := 18) (n := 12) (by decide +kernel) rfl
  have h19 := label_ghost hA (l := gotLabel "getenv") (r := 3) (j := 19) (n := 8) (by decide +kernel) rfl
  have h17 : g 17 = rspOf m - BitVec.ofNat 64 48 := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show [(g 17, 56), (g 5, 24), (g 18, 12), (g 19, 8)] = _
  rw [h17, h18, h19, show g 5 = reg m .rdi from hA.fixed.regs .rdi]
  rfl

/-- **The entry.** -/
theorem PreAt.entry_at (h : PreAt ks rt S σ m) (hS : 48 ≤ S) :
    At2 k m 48 (RtOut σ S 48 m) NoH entry (fun _ d ↦ d = m) (g0 m) ⟨m, Host.addrOf k⟩ (rtRel σ.own) := by
  have hO := h.regs hS
  have hreg := entry_regions m
  refine (At2.entry2 (hO.wf hreg rfl) (fun w hw i hi ↦ ?_) (fun r b n hr i hi ↦ (hO.byte r b n (hreg ▸ hr) i hi).2) rfl).toRel
  have hb : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (frameL 48 m (blks m))[r]? = some (b, n) → (entry.envAt k (g0 m) m).base r = b :=
    fun hr ↦ Env.base_eq (hreg ▸ hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · refine (congrArg (fun b ↦ m.dmem.get? (b + BitVec.ofNat 64 (0 + i))) (hb (r := 2) rfl)).trans ?_
    rw [Nat.zero_add, h.free.get? hi]
    simp [byteOf, Sym.eval]
  · refine (congrArg (fun b ↦ m.dmem.get? (b + BitVec.ofNat 64 (0 + i))) (hb (r := 3) rfl)).trans ?_
    rw [Nat.zero_add, h.bound.get? hi, byteOf, Nat.pow_mul]
    rfl

/-- **From `getenv`'s return to the closure's.** -/
theorem post_ret (hp : NativeRustcX64.Placed code k) (h : PreAt ks rt S σ m) (hS : 48 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m 48 (RtOut σ S 48 m) NoH post (PostP rt σ m) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∃ σ', RtBack rt S σ σ' (InRange (reg m .rdi) 8) m st'.data ∧
        ∀ i < 8, st'.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = some (byteOf 18446744073709551615#64 i)) st := by
  have hreg : (post.envAt k g st.data).regions = frameL 48 m (blks m) := post_regions hA
  obtain ⟨h20, σ', hnow⟩ := hA.p
  refine At2.walk hp hA wPost ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · have hw0 := fun (t : Nat) (ht : t < 8) ↦ leaf_bytes hm (r := 1) (off := 0) (w := 8) (b := reg m .rdi) (n := 24) (by rw [hreg]; rfl) (by decide)
      (v := .lit 18446744073709551615) (by decide +kernel) ht
    have hlk := fun (t : Nat) (ht : t < 4) ↦ leaf_bytes hm (r := 2) (off := 0) (w := 4) (b := addrOf envLockLabel) (n := 12) (by rw [hreg]; rfl)
      (by decide) (v := .lit 0) (by decide +kernel) ht
    have hnow' := hnow.leaf (h.regs hS) hreg hA.wf rfl hm hm.df (sz := [56, 24, 12, 8]) rfl (L := [(1, 0, 8), (2, 0, 4)]) (by decide +kernel)
      (by decide)
    obtain ⟨h1, h2, h3⟩ := rt_exit hS hA hm hpc (lim := [(1, 0, 8), (2, 0, 4)]) (by decide +kernel) hnow' (G := InRange (reg m .rdi) 8)
      fun q hq hs hg ↦ by
        rcases inLim_frame h.rtp.1 hS hreg (by decide) hq with h' | ⟨p, hp', r, b, e, hb, q1, q2⟩
        · exact absurd h' hs
        have lock : b = (addrOf envLockLabel, 12) → p.2.1 = 0 → p.2.2 = 4 → st'.data.dmem.get? q = m.dmem.get? q := fun hb h1 h2 ↦ by
          rw [hb, h1] at q1
          rw [hb, h2] at q2
          obtain ⟨i, hi, rfl⟩ := addr_of_range q1 q2
          have := hlk i hi
          rw [Nat.zero_add] at this
          rw [this, h.free.get? hi]
          simp [byteOf, Sym.eval]
        simp only [post, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl
        · exact absurd e (by simp)
        · obtain rfl : r = 1 := by simpa using e.symm
          exact lock (Option.some.inj hb).symm rfl rfl
        · obtain rfl : r = 0 := by simpa using e.symm
          obtain rfl : (reg m .rdi, 24) = b := Option.some.inj hb
          refine absurd ?_ hg
          obtain ⟨i, hi, rfl⟩ := addr_of_range q1 q2
          exact inRange_base_add hi
        · obtain rfl : r = 1 := by simpa using e.symm
          exact lock (Option.some.inj hb).symm rfl rfl
    refine ⟨h1, h2, σ', h3, fun i hi ↦ ?_⟩
    have := hw0 i hi
    rwa [Nat.zero_add] at this
  · have hc := hc.1
    simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits] at hc
    exact absurd h20 hc

/-- **The closure of `getenv` at a variable that is not set**: it stores "no value" in the first 8 bytes of `out`, gives `ENV_LOCK` back as it
was, and hands out nothing. -/
theorem closure_spec_at (hp : NativeRustcX64.Placed code k) (hge : GetenvUnsetSpec ks rt S0) (hS : S0 + 48 ≤ S) (σ : RtState) :
    Spec (Kraken.label! label) (PreAt ks rt S σ) (fun m m' ↦ ∃ σ', RtBack rt S σ σ' (InRange (reg m .rdi) 8) m m' ∧
      ∀ i < 8, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = some (byteOf 18446744073709551615#64 i)) := by
  intro m h
  rw [show Kraken.label! label = Host.addrOf k from hp.label (j := 0) rfl]
  have hS48 : 48 ≤ S := by omega
  have hO := h.regs hS48
  have hreg := entry_regions m
  have hA := h.entry_at (k := k) hS48
  refine At2.walk hp hA wEntry ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hsp : rspOf st1.data = rspOf m - BitVec.ofNat 64 48 := rsp_base hm rfl (n := 56) (by
    show (entry.regions (g0 m))[0]? = _
    rw [hreg]; rfl)
  have hrdi : reg st1.data .rdi = reg m .rsi := (hm.regs .rdi (.var 4) rfl).trans (hA.fixed.regs .rsi)
  have hnow := (RtNow.entry h.rtp h.df).leaf hO hreg hA.wf rfl hm hm.df (sz := [56, 24, 12, 8]) rfl (L := [(0, 0, 48), (2, 0, 4)])
    (by decide +kernel) (by decide)
  have hk : KeptRel (rtRel σ.own) m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt := hnow.pre h.rtp hS hsp hk
  have hkey : ∀ i < ks.length, st1.data.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) := fun i hi ↦ by
    refine keep_blk h.rtp hS48 hA hreg hm (lim := [(0, 0, 48), (2, 0, 4)]) (by decide +kernel) (by decide)
      ⟨by rw [h.key i hi]; rfl, (h.keyOff i hi).1, (h.keyOff i hi).2.1⟩ fun p hp' r b e hb q1 q2 ↦ (h.keyOff i hi).2.2 ?_
    simp only [entry, Cut2.entry, Cut.entry, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact absurd e (by simp)
    · obtain rfl : r = 1 := by simpa using e.symm
      obtain rfl : (addrOf envLockLabel, 12) = b := Option.some.inj hb
      exact (inRange_iff h.lock.noWrap).mpr ⟨by simpa using q1, by simp only at q2 ⊢; omega⟩
  refine Eventually.bind (rt_call (B := post) (P' := PostP rt σ m) hO h.rtp hA hreg hm hpc hS hsp hnow (hge σ)
    ⟨hrt, hnow.df, ?_, ?_, by rw [hrdi]; exact h.keyNw, fun i hi ↦ ?_⟩ rfl (res := [(.rax, 20)]) (lim := [(0, 0, 48), (2, 0, 4)]) (clim := [])
    (p := 4) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) fun st2 ⟨⟨σ', hpost, hlive, hhole⟩, hdf, hrax⟩ ↦ ?_)
    fun st2 ⟨g', hB⟩ ↦ post_ret hp h hS48 hB
  · rw [hsp, frame_nat h.rtp.1 hS48]
    have := h.align
    have := h.rtp.1.1
    omega
  · rw [hrdi]
    exact fun i hi ↦ (hkey i hi).trans (h.key i hi)
  · rw [hrdi]
    exact ⟨(h.keyOff i hi).1, fun hq ↦ (h.keyOff i hi).2.1 (callee_ret h.rtp.1 hS hsp hq)⟩
  · refine ⟨σ', fun _ ↦ False, ⟨hpost, fun q ho ↦ (hpost.2.2.2.2.1 q ho).imp_right fun h ↦ h.elim id False.elim, hlive, hhole, hdf⟩,
      fun _ h ↦ h.elim, fun hn ↦ ⟨?_, σ', hn⟩⟩
    rw [← hrax]
    simp [gC, NativeRustcX64.reg]

/-- **The closure of `getenv` at the key `DBG_PROF`**, for a C library whose `getenv` returns `0` there: it stores "no value" in the first 8
bytes of `out`, gives `ENV_LOCK` back as it was, and hands out nothing. -/
theorem closure_spec (hp : NativeRustcX64.Placed code k) (hge : GetenvDbgProfSpec rt S0) (hS : S0 + 48 ≤ S) (σ : RtState) :
    Spec (Kraken.label! label) (Pre rt S σ) (fun m m' ↦ ∃ σ', RtBack rt S σ σ' (InRange (reg m .rdi) 8) m m' ∧
      ∀ i < 8, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = some (byteOf 18446744073709551615#64 i)) :=
  closure_spec_at hp hge hS σ

end

end

#guard_axioms closure_spec_at
#guard_axioms closure_spec

end ProverAsm.Runtime.X64.EnvLookup.Closure
