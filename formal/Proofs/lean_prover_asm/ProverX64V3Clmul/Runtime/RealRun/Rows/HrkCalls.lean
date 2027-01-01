module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.PKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rseq
public import ProverAsm.Runtime.X64.Hrk.Contract
public import ProverAsm.Runtime.X64.Hrk.Bounds
import ProverAsm.Heavy

/-!
# The five functions for random bytes on a real run: `HrkCallsOn`, call by call, and `PathMaskAt`

`HrkCallsOn r rt S e V` (`ProverAsm/Runtime/X64/Hrk/Bounds.lean`) says of each call of `getrandom`, `syscall` (318), `read`, `open64` and
`__errno_location`: from a state `m` at the entry that has the precondition, IF the call returns, the return has the postcondition. A run
shows it for the calls that it makes. The record has, for each call site of the code of `hashmap_random_keys` (`HrkSite`), three stops:
the call (`call`, an anchor), the entry of the library's function after it, on the same thread (`a`), and its return (`b`: `ret`).

**The ghosts the checks choose**: `S := libStackW2` (the stack `rt.budget` of the contracts); `σ := Stop.σ` at `a` and `σ' := Stop.σ` at `b`; `V := fun _ _ ↦ True`
(its clause is trivial); `U` is `True` in `HrkCallsOn`; `e := RAX` at the return of `__errno_location`. **Not checked**: the runtime's invariant `rt.Inv σ' b.dmem`
(a free predicate; each lemma takes it as a hypothesis), and `Trace r`, `r i = a`: the record is of one run.

**A call that the run does not make is `not reached`** (the premises of its pair say which stop). A pair has the premises
`pre` (the clause's hypothesis at `a`), `return` (the stop `b` is the return of the call at `a`), and the postcondition's parts, each its own check, with
a lemma `check = true → part` (`ioPostWith_of`, `errnoPost_of`, `getrandomPre_of`, `syscallPre_of`, `readPre_of`, `open64Pre_of`, `countOk_of`).
`PathMaskAt` is `pathMaskB`, with `pathMask_of`.

**The kernel's writes.** The checks of a pair read the return `b` as `b.keepRseq a` (`Rseq.lean`): the bytes of the thread's `rseq` block (28 bytes at `fs_base - 352`) are as at the entry, for the kernel writes them on a migration, not the call. Every other byte is the record's (`byteAt_keepRseq`); what a check shows holds of `b.keepRseq a`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (RegionsApart InRegions)

@[expose] public section

/-! ## The ghost state at a stop -/

/-- `(s.σ R).own` at the byte `p`. -/
def inOwnB (R : Rec) (s : Stop) (p : Nat) : Bool :=
  inRegionsB (s.ownRanges R) p && !inRegionsB ((s.liveBV).getD []) p

/-- `scratch s.data S` at the byte `p`. -/
def scratchB (s : Stop) (S : Nat) (p : Nat) : Bool := inRegionsB [(s.reg .rsp - BitVec.ofNat 64 S, S)] p

/-- The byte `p` is not data memory at the stop. -/
def unmappedB (s : Stop) (p : Nat) : Bool := (byteAt s.dataRegions p).isNone

/-- Each byte of a data region of either stop, outside `ex`, is the same in both. (The bytes are compared first: `ex` is only asked of the few that differ.) -/
def agreeB (s0 s : Stop) (ex : Nat → Bool) : Bool :=
  let r0 := s0.dataRegions
  let r := s.dataRegions
  fits r0 && fits r && (r0 ++ r).all fun g ↦
    allBelow (fun i ↦ byteAt r (g.base + i) == byteAt r0 (g.base + i) || ex (g.base + i)) g.size

/-- Each byte of a data region of `s0`, outside `ex`, is data memory at `s`. -/
def keptOffB (s0 s : Stop) (ex : Nat → Bool) : Bool :=
  let r0 := s0.dataRegions
  let r := s.dataRegions
  fits r0 && fits r && r0.all fun g ↦
    allBelow (fun i ↦ (byteAt r (g.base + i)).isSome || ex (g.base + i)) g.size

/-- The data regions that make the runtime's own memory (`Stop.ownRanges`). -/
def ownRegions (R : Rec) (s : Stop) : List Region :=
  s.dataRegions.filter fun g ↦ g.name != R.progName s && !s.threads.any fun t ↦ decide (t.stackLo ≤ g.base ∧ g.base < t.stackHi)

/-- The callee-saved registers of the two stops are the same. -/
def savedB (a b : Stop) : Bool := [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r ↦ decide (b.reg r = a.reg r)

/-- `SameThreads (a.σ R) (b.σ R)`: the threads' `fs_base`, in order. -/
def sameThreadsB (a b : Stop) : Bool :=
  (List.range (max a.threads.length b.threads.length)).all fun i ↦
    (a.threads[i]?.map (·.fsBase)).getD 0 == (b.threads[i]?.map (·.fsBase)).getD 0

/-- `(b.σ R).live = (a.σ R).live`. -/
def sameLiveB (a b : Stop) : Bool := (a.liveBV).getD [] == (b.liveBV).getD []

/-- `NoGift (s0.σ R) (s.σ R) s0.data`, with the live blocks the same (`sameLiveB`, so the blocks need not be asked of each byte): each byte of the runtime's regions at `s` is in its regions at `s0`, or was not data memory there. -/
def noGiftB (R : Rec) (s0 s : Stop) : Bool :=
  let r0 := s0.dataRegions
  let own0 := s0.ownRanges R
  sameLiveB s0 s && fits r0 && fits s.dataRegions && (ownRegions R s).all fun g ↦
    allBelow (fun i ↦ inRegionsB own0 (g.base + i) || (byteAt r0 (g.base + i)).isNone) g.size

/-- The memory outside the runtime's, the scratch stack, the buffers `Gr` and the bytes that were not data memory, is as it was. -/
def rtSameOutsideB (R : Rec) (a b : Stop) (S : Nat) (Gr : List (BitVec 64 × Nat)) : Bool :=
  agreeB a b fun p ↦ inOwnB R a p || scratchB a S p || inRegionsB Gr p || unmappedB a p

/-! ## Preconditions -/

section
variable [Kraken.Labels]

/-- `CallPre rt S σ m` but the runtime's invariant, for `σ := Stop.σ`. -/
def callPreB (R : Rec) (a : Stop) (S : Nat) : Bool :=
  rtPreB R a S && dfB a && decide ((a.reg .rsp).toNat % 16 = 8)

/-- `CallerBytes σ S m buf n` for `σ := Stop.σ`. -/
def callerBytesB (R : Rec) (a : Stop) (S : Nat) (buf : BitVec 64) (n : Nat) : Bool :=
  mappedAtB a buf n && noWrapB buf n && ownedOffB R a S buf n

/-- `LenOk`. -/
def lenOkB (n : BitVec 64) : Bool := decide (0 < n.toNat ∧ n.toNat ≤ 16)

/-- `FlagsOk`. -/
def flagsOkB (f : BitVec 64) : Bool := decide (f = 1#64 ∨ f = 4#64)

/-- The stop is at the entry of the library's function. -/
def atEntryB (a : Stop) (l : Label) : Bool := decide (Int64.ofNat a.pc = Kraken.label! l)

/-- `Linked m l`. -/
def linkedB (a : Stop) (l : Label) : Bool := slotBoundB a l && decide ((Kraken.label! l).toBitVec ≠ 0#64)

/-- The precondition of `getrandom` (RDI, RSI, RDX). -/
def getrandomPreB (R : Rec) (a : Stop) (S : Nat) : Bool :=
  atEntryB a "getrandom" && linkedB a "getrandom" && callPreB R a S && lenOkB (a.reg .rsi) && flagsOkB (a.reg .rdx) &&
    callerBytesB R a S (a.reg .rdi) (a.reg .rsi).toNat

/-- The precondition of `syscall(318, buf, len, flags)` (RDI, RSI, RDX, RCX). -/
def syscallPreB (R : Rec) (a : Stop) (S : Nat) : Bool :=
  atEntryB a "syscall" && callPreB R a S && decide ((a.reg .rdi).toNat = 318) && lenOkB (a.reg .rdx) && flagsOkB (a.reg .rcx) &&
    callerBytesB R a S (a.reg .rsi) (a.reg .rdx).toNat

/-- The precondition of `read(fd, buf, len)` (RSI, RDX). -/
def readPreB (R : Rec) (a : Stop) (S : Nat) : Bool :=
  atEntryB a "read" && callPreB R a S && lenOkB (a.reg .rdx) && callerBytesB R a S (a.reg .rsi) (a.reg .rdx).toNat

/-- The precondition of `open64("/dev/urandom", O_RDONLY | O_CLOEXEC, 0o666)` (RDI, RSI, RDX). -/
def open64PreB (R : Rec) (a : Stop) (S : Nat) : Bool :=
  atEntryB a "open64" && callPreB R a S && callerBytesB R a S (a.reg .rdi) 13 && bytesB a (a.reg .rdi) urandomPath &&
    decide (a.reg .rsi = 524288#64) && decide (a.reg .rdx = 438#64)

/-- The precondition of `__errno_location`. -/
def errnoPreB (R : Rec) (a : Stop) (S : Nat) : Bool := atEntryB a "__errno_location" && callPreB R a S

/-! ## Postconditions -/

/-- **The return of the call from `a`**: `b` is at the address that `a`'s RSP holds, with RSP 8 above. -/
def backB (a b : Stop) : Bool := decide (b.reg .rsp = a.reg .rsp + 8#64) && wordAtB a (a.reg .rsp) 8 b.pc

/-- The parts of `IoPostWith` that have a check, with the buffers `Gr`: the runtime's state (`RtPost` but its invariant, with `σ' := Stop.σ`), `NoGift`, the live blocks, `HoleKept` and `df`. -/
def ioPostB (R : Rec) (a b : Stop) (S : Nat) (Gr : List (BitVec 64 × Nat)) : Bool :=
  savedB a b && keptOffB a b (inOwnB R a) && rtPreB R b 0 && rtSameOutsideB R a b S Gr && noGiftB R a b && sameThreadsB a b &&
    sameLiveB a b && fits b.dataRegions && holeB b && dfB b

/-- `CountOk n m'`. -/
def countOkB (n : Nat) (b : Stop) : Bool := decide (b.reg .rax = -1#64 ∨ (b.reg .rax).toNat ≤ n)

/-- The postcondition of `__errno_location`: `NoEffectPost S m m'`, `RAX = e`, `ErrnoOwned σ m'.dmem e`, `df`. -/
def errnoPostB (R : Rec) (a b : Stop) (S : Nat) (e : BitVec 64) : Bool :=
  agreeB a b (scratchB a S) && savedB a b && keptOffB a b (fun _ ↦ false) && decide (b.reg .rax = e) && mappedAtB b e 4 && noWrapB e 4 &&
    (List.range 4).all (fun i ↦ inOwnB R a (e + BitVec.ofNat 64 i).toNat) && dfB b

/-- `PathMaskAt` at the stop. -/
def pathMaskB (s : Stop) : Bool := bytesB s (Kraken.label! ".LCPI1124_0").toBitVec pathMask

end

end

/-! ## The lemmas -/

public section

theorem inRegionsB_iff {R : List (BitVec 64 × Nat)} {p : BitVec 64} : inRegionsB R p.toNat = true ↔ InRegions R p := by
  simp only [inRegionsB, List.any_eq_true, decide_eq_true_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  constructor <;> rintro ⟨r, hr, h⟩ <;> exact ⟨r, hr, h⟩

theorem inOwnB_iff {R : Rec} {s : Stop} {p : BitVec 64} : inOwnB R s p.toNat = true ↔ (s.σ R).own p := by
  have h1 := @inRegionsB_iff (s.ownRanges R) p
  have h2 := @inRegionsB_iff ((s.liveBV).getD []) p
  show _ ↔ InRegions _ p ∧ ¬ InRegions _ p
  unfold inOwnB
  rw [Bool.and_eq_true, h1, ← h2]
  simp

theorem scratchB_iff {s : Stop} {S : Nat} {p : BitVec 64} : scratchB s S p.toNat = true ↔ scratch s.data S p := by
  unfold scratchB scratch
  rw [inRegionsB_iff, Stop.rsp_data]
  constructor
  · rintro ⟨r, hr, h⟩
    rw [List.mem_singleton.mp hr] at h
    exact h
  · intro h
    exact ⟨_, List.mem_singleton_self _, h⟩

theorem unmappedB_iff {s : Stop} (hf : fits s.dataRegions = true) {p : BitVec 64} : unmappedB s p.toNat = true ↔ (s.data.dmem.get? p).isNone = true := by
  rw [Stop.dmem_data, toMem_get? hf]
  rfl

theorem has_of_byteAt_isSome {rs : List Region} {a : Nat} (h : (byteAt rs a).isSome = true) : ∃ g ∈ rs, g.has a = true := by
  induction rs with
  | nil => simp [byteAt] at h
  | cons g gs ih =>
    by_cases hg : g.has a = true
    · exact ⟨g, List.mem_cons_self .., hg⟩
    · have h2 : byteAt (g :: gs) a = byteAt gs a := by simp [byteAt, hg]
      rw [h2] at h
      obtain ⟨g', hg', h'⟩ := ih h
      exact ⟨g', List.mem_cons_of_mem _ hg', h'⟩

/-- A byte of the runtime's regions is in one of its data regions of the stop. -/
theorem ownRanges_has {R : Rec} {s : Stop} (hf : fits s.dataRegions = true) {p : BitVec 64} (h : InRegions (s.ownRanges R) p) :
    ∃ g ∈ ownRegions R s, g.has p.toNat = true := by
  obtain ⟨r, hr, hin⟩ := h
  have hr' : r ∈ (ownRegions R s).map fun g ↦ (BitVec.ofNat 64 g.base, g.size) := hr
  simp only [List.mem_map] at hr'
  obtain ⟨g, hg, rfl⟩ := hr'
  refine ⟨g, hg, ?_⟩
  have hfit := of_decide_eq_true (List.all_eq_true.mp hf g (List.mem_filter.mp hg).1)
  unfold InRange at hin
  dsimp only at hin
  have hpos : 0 < g.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hin
  have hb : g.base < 2 ^ 64 := by omega
  have hw : NoWrap (BitVec.ofNat 64 g.base) g.size := by
    unfold NoWrap
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    exact hfit
  have := inRange_toNat hw hin
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at this
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem agree_of {s0 s : Stop} {ex : Nat → Bool} (h : agreeB s0 s ex = true) {p : BitVec 64} (hp : ex p.toNat = false) :
    s.data.dmem.get? p = s0.data.dmem.get? p := by
  simp only [agreeB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨f0, f⟩, hall⟩ := h
  rw [Stop.dmem_data, Stop.dmem_data, toMem_get? f, toMem_get? f0]
  by_cases hex : ∃ g ∈ s0.dataRegions ++ s.dataRegions, g.has p.toNat = true
  · obtain ⟨g, hg, hhas⟩ := hex
    simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at hhas
    have := allBelow_iff.mp (hall g hg) (p.toNat - g.base) (by omega)
    rw [show g.base + (p.toNat - g.base) = p.toNat by omega, hp, Bool.or_false] at this
    exact beq_iff_eq.mp this
  · simp only [not_exists, not_and, Bool.not_eq_true] at hex
    rw [byteAt_none fun g hg ↦ hex g (List.mem_append_right _ hg),
      byteAt_none fun g hg ↦ hex g (List.mem_append_left _ hg)]

theorem keptOff_of {s0 s : Stop} {ex : Nat → Bool} (h : keptOffB s0 s ex = true) {p : BitVec 64} (hp : ex p.toNat = false)
    (hs : (s0.data.dmem.get? p).isSome = true) : (s.data.dmem.get? p).isSome = true := by
  simp only [keptOffB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨f0, f⟩, hall⟩ := h
  rw [Stop.dmem_data, toMem_get? f0] at hs
  rw [Stop.dmem_data, toMem_get? f]
  obtain ⟨g, hg, hhas⟩ := has_of_byteAt_isSome hs
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at hhas
  have := allBelow_iff.mp (hall g hg) (p.toNat - g.base) (by omega)
  rw [show g.base + (p.toNat - g.base) = p.toNat by omega, hp, Bool.or_false] at this
  exact this

theorem noGift_of {R : Rec} {s0 s : Stop} (h : noGiftB R s0 s = true) : NoGift (s0.σ R) (s.σ R) s0.data := by
  simp only [noGiftB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hlv, f0⟩, f⟩, hall⟩ := h
  intro p hp
  obtain ⟨g, hg, hhas⟩ := ownRanges_has f hp.1
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at hhas
  have := allBelow_iff.mp (hall g hg) (p.toNat - g.base) (by omega)
  rw [show g.base + (p.toNat - g.base) = p.toNat by omega, Bool.or_eq_true] at this
  rcases this with h1 | h1
  · refine Or.inl ⟨inRegionsB_iff.mp h1, ?_⟩
    have := hp.2
    show ¬ InRegions ((s0.liveBV).getD []) p
    rw [beq_iff_eq.mp hlv]
    exact this
  · exact Or.inr ((unmappedB_iff f0).mp h1)

theorem rtSameOutside_of {R : Rec} {a b : Stop} {S : Nat} {buf : BitVec 64} {n : Nat} (h : rtSameOutsideB R a b S [(buf, n)] = true) :
    SameOutside a.data.dmem b.data.dmem (fun p ↦ (a.σ R).own p ∨ scratch a.data S p ∨ InRange buf n p ∨ (a.data.dmem.get? p).isNone) := by
  have f0 : fits a.dataRegions = true := by
    simp only [rtSameOutsideB, agreeB, Bool.and_eq_true] at h
    exact h.1.1
  intro p hp
  refine agree_of h (Bool.eq_false_iff.mpr fun hx ↦ hp ?_)
  simp only [Bool.or_eq_true] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact Or.inl (inOwnB_iff.mp hx)
  · exact Or.inr (Or.inl (scratchB_iff.mp hx))
  · refine Or.inr (Or.inr (Or.inl ?_))
    obtain ⟨r, hr, h⟩ := inRegionsB_iff.mp hx
    rw [List.mem_singleton.mp hr] at h
    exact h
  · exact Or.inr (Or.inr (Or.inr ((unmappedB_iff f0).mp hx)))

theorem savedB_of {a b : Stop} (h : savedB a b = true) : ∀ r, calleeSaved r = true → b.data.regs.get64 r = a.data.regs.get64 r := by
  intro r hr
  simp only [savedB, List.all_eq_true, decide_eq_true_eq] at h
  have hm : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
    cases r <;> simp_all [calleeSaved]
  exact h r hm

theorem sameThreads_of {R : Rec} {a b : Stop} (h : sameThreadsB a b = true) : SameThreads (a.σ R) (b.σ R) := by
  simp only [sameThreadsB, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  refine ⟨?_, rfl⟩
  funext i
  show BitVec.ofNat 64 ((b.threads[i]?.map (·.fsBase)).getD 0) = BitVec.ofNat 64 ((a.threads[i]?.map (·.fsBase)).getD 0)
  by_cases hi : i < max a.threads.length b.threads.length
  · rw [h i hi]
  · have h1 : a.threads[i]? = none := List.getElem?_eq_none (by omega)
    have h2 : b.threads[i]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2]

/-- **The check of `IoPostWith`'s runtime state**, given the runtime's invariant at `b`. `again`: any. -/
theorem ioPostWith_of {rt : Runtime} {R : Rec} {a b : Stop} {S : Nat} {buf : BitVec 64} {n : Nat} [Kraken.Labels]
    {again : MachineData → Prop} (h : ioPostB R a b S [(buf, n)] = true) (hinv : rt.Inv (b.σ R) b.data.dmem) :
    IoPostWith rt (fun _ _ _ _ ↦ True) S (a.σ R) (InRange buf n) again a.data b.data := by
  simp only [ioPostB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsv, hkp⟩, hrt⟩, hso⟩, hng⟩, hth⟩, hlv⟩, hfb⟩, hho⟩, hdf⟩ := h
  have hng' := noGift_of hng
  have hrt' := rtPre_of hrt hinv
  have hhole := hole_of hfb hho
  refine ⟨⟨b.σ R, ⟨⟨savedB_of hsv, fun p hp hs ↦ keptOff_of hkp (Bool.eq_false_iff.mpr fun hx ↦ hp (Or.inl (inOwnB_iff.mp hx))) hs⟩, hinv,
    hrt'.2.2.1, rtSameOutside_of hso, fun p hp ↦ (hng' p hp).elim Or.inl fun hn ↦ Or.inr (Or.inl hn), hrt'.2.2.2.2.1, sameThreads_of hth⟩,
    hng', ?_, fun p hp _ ↦ hhole p hp, fun _ ↦ trivial⟩, df_of hdf⟩
  exact (beq_iff_eq.mp hlv).symm

theorem countOk_of {n : Nat} {b : Stop} (h : countOkB n b = true) : CountOk n b.data := by
  simpa [countOkB, CountOk, Stop.reg_data] using h

theorem callPre_of [Kraken.Labels] {rt : Runtime} {R : Rec} {a : Stop} {S : Nat} (h : callPreB R a S = true) (hinv : rt.Inv (a.σ R) a.data.dmem) :
    CallPre rt S (a.σ R) a.data := by
  simp only [callPreB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨rtPre_of h.1.1 hinv, df_of h.1.2, by rw [Stop.rsp_data]; exact h.2⟩

theorem callerBytes_of [Kraken.Labels] {R : Rec} {a : Stop} {S : Nat} {buf : BitVec 64} {n : Nat} (h : callerBytesB R a S buf n = true) :
    CallerBytes (a.σ R) S a.data buf n := by
  simp only [callerBytesB, Bool.and_eq_true] at h
  have hw := noWrap_of h.1.2
  exact ⟨mappedAt_of h.1.1, hw, fun i hi ↦ ownedOff_of h.2 _ (inRange_at hw hi)⟩

theorem lenOk_of {n : BitVec 64} (h : lenOkB n = true) : LenOk n := by
  have h' : decide (0 < n.toNat ∧ n.toNat ≤ 16) = true := h
  exact of_decide_eq_true (p := 0 < n.toNat ∧ n.toNat ≤ 16) h'

theorem flagsOk_of {f : BitVec 64} (h : flagsOkB f = true) : FlagsOk f := by
  have h' : decide (f = 1#64 ∨ f = 4#64) = true := h
  exact of_decide_eq_true (p := f = 1#64 ∨ f = 4#64) h'

theorem linked_of [Kraken.Labels] {a : Stop} {l : Label} (h : linkedB a l = true) : Linked a.data l := by
  simp only [linkedB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨slotBound_of h.1, h.2⟩

/-- **The precondition of `getrandom`.** -/
theorem getrandomPre_of [Kraken.Labels] {rt : Runtime} {R : Rec} {a : Stop} {S : Nat} (h : getrandomPreB R a S = true)
    (hinv : rt.Inv (a.σ R) a.data.dmem) :
    Linked a.data "getrandom" ∧ CallPre rt S (a.σ R) a.data ∧ LenOk (reg a.data .rsi) ∧ FlagsOk (reg a.data .rdx) ∧
      CallerBytes (a.σ R) S a.data (reg a.data .rdi) (reg a.data .rsi).toNat := by
  simp only [getrandomPreB, Bool.and_eq_true] at h
  exact ⟨linked_of h.1.1.1.1.2, callPre_of h.1.1.1.2 hinv, lenOk_of h.1.1.2, flagsOk_of h.1.2, callerBytes_of h.2⟩

/-- **The precondition of `syscall`.** -/
theorem syscallPre_of [Kraken.Labels] {rt : Runtime} {R : Rec} {a : Stop} {S : Nat} (h : syscallPreB R a S = true)
    (hinv : rt.Inv (a.σ R) a.data.dmem) :
    CallPre rt S (a.σ R) a.data ∧ (reg a.data .rdi).toNat = 318 ∧ LenOk (reg a.data .rdx) ∧ FlagsOk (reg a.data .rcx) ∧
      CallerBytes (a.σ R) S a.data (reg a.data .rsi) (reg a.data .rdx).toNat := by
  simp only [syscallPreB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨callPre_of h.1.1.1.1.2 hinv, h.1.1.1.2, lenOk_of h.1.1.2, flagsOk_of h.1.2, callerBytes_of h.2⟩

/-- **The precondition of `read`.** -/
theorem readPre_of [Kraken.Labels] {rt : Runtime} {R : Rec} {a : Stop} {S : Nat} (h : readPreB R a S = true)
    (hinv : rt.Inv (a.σ R) a.data.dmem) :
    CallPre rt S (a.σ R) a.data ∧ LenOk (reg a.data .rdx) ∧ CallerBytes (a.σ R) S a.data (reg a.data .rsi) (reg a.data .rdx).toNat := by
  simp only [readPreB, Bool.and_eq_true] at h
  exact ⟨callPre_of h.1.1.2 hinv, lenOk_of h.1.2, callerBytes_of h.2⟩

/-- **The precondition of `open64`.** -/
theorem open64Pre_of [Kraken.Labels] {rt : Runtime} {R : Rec} {a : Stop} {S : Nat} (h : open64PreB R a S = true)
    (hinv : rt.Inv (a.σ R) a.data.dmem) :
    CallPre rt S (a.σ R) a.data ∧ CallerBytes (a.σ R) S a.data (reg a.data .rdi) 13 ∧ BytesAt a.data.dmem (reg a.data .rdi) urandomPath ∧
      reg a.data .rsi = 524288#64 ∧ reg a.data .rdx = 438#64 := by
  simp only [open64PreB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨callPre_of h.1.1.1.1.2 hinv, callerBytes_of h.1.1.1.2, bytes_of h.1.1.2, h.1.2, h.2⟩

/-- **The postcondition of `__errno_location`**, with `σ := Stop.σ` at `a`. -/
theorem errnoPost_of [Kraken.Labels] {R : Rec} {a b : Stop} {S : Nat} {e : BitVec 64} (h : errnoPostB R a b S e = true) :
    NoEffectPost S a.data b.data ∧ reg b.data .rax = e ∧ ErrnoOwned (a.σ R) b.data.dmem e ∧ b.data.df = false := by
  simp only [errnoPostB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hag, hsv⟩, hkp⟩, hrax⟩, hmap⟩, hnw⟩, hown⟩, hdf⟩ := h
  refine ⟨⟨fun p hp ↦ agree_of hag (Bool.eq_false_iff.mpr fun hx ↦ hp (scratchB_iff.mp hx)),
    savedB_of hsv, fun p hs ↦ keptOff_of hkp rfl hs⟩, hrax, ⟨mappedAt_of hmap, noWrap_of hnw, fun i hi ↦ inOwnB_iff.mp (hown i hi)⟩, df_of hdf⟩

/-- **`PathMaskAt` from the check.** -/
theorem pathMask_of [Kraken.Labels] {s : Stop} (h : pathMaskB s = true) : PathMaskAt s.data.dmem := bytes_of h

end

#guard_axioms agree_of
#guard_axioms keptOff_of
#guard_axioms noGift_of
#guard_axioms rtSameOutside_of
#guard_axioms ioPostWith_of
#guard_axioms errnoPost_of
#guard_axioms getrandomPre_of
#guard_axioms syscallPre_of
#guard_axioms readPre_of
#guard_axioms open64Pre_of
#guard_axioms countOk_of
#guard_axioms pathMask_of

end ProverX64V3Clmul.Runtime.RealRun

/-! ## The rows' premises -/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- **A call site of one of the five functions in the code of `hashmap_random_keys`**: the function `fn` calls the library's `lib` at directive `dir`. -/
structure HrkSite where
  fn : String
  short : String
  dir : Nat
  lib : String

/-- The call (the anchor), the entry of the library's function after it, its return: the ids of the stops. -/
def HrkSite.call (x : HrkSite) : String := s!"{x.fn}@{x.dir}"
def HrkSite.entry (x : HrkSite) : String := s!"{x.lib}=<{x.call}"
def HrkSite.ret (x : HrkSite) : String := s!"ret<{x.entry}"

def HrkSite.stops (x : HrkSite) : List StopReq := [
  { id := x.call, sym := some x.fn, directive := some x.dir },
  { id := x.entry, sym := some x.lib, after := some x.call, sameThread := true },
  { id := x.ret, after := some x.entry, ret := true }]

/-- The text of a pair's name. -/
def HrkSite.label (x : HrkSite) : String := s!"{x.lib} at {x.short}@{x.dir}"

/-- The ghosts that a pair's checks choose. -/
def hrkGhosts (c : Ctx) (a : Stop) : String :=
  s!"S = {libStackW2}; σ, σ' := Stop.σ at the entry and at the return; V := fun _ _ ↦ True; U := True; {a.σText c.rcd}"

def hrkRegs (a : Stop) : String := s!"rdi {a.reg .rdi} rsi {a.reg .rsi} rdx {a.reg .rdx} rcx {a.reg .rcx} rsp {a.reg .rsp} pc {a.pc}"

/-- **The clause's precondition** at the entry `a` (`getrandomPre_of` and its siblings). -/
def HrkSite.preB (x : HrkSite) (h : Host) (R : Rec) (a : Stop) : Bool :=
  letI : Host := h
  match x.lib with
  | "getrandom" => getrandomPreB R a libStackW2
  | "syscall" => syscallPreB R a libStackW2
  | "read" => readPreB R a libStackW2
  | "open64" => open64PreB R a libStackW2
  | _ => errnoPreB R a libStackW2

/-- **A call whose precondition must hold**: `__errno_location`'s (`CallPre` alone), and every call of the code of `hashmap_random_keys`. For another call of `read`, `syscall` or `open64`
(a file, a futex) a false precondition is no failure: the clause says nothing of that call. -/
def HrkSite.expect (x : HrkSite) : Bool := x.lib == "__errno_location" || x.short == "hashmap_random_keys"

/-- The answer for a call whose precondition is false and need not hold. -/
def vacuousAt (a : Stop) : Verdict := .notChecked s!"vacuous: the precondition is false at this call, so the clause says nothing of it ({hrkRegs a})"

/-- The premise `pre` of a pair. -/
def HrkSite.preP (x : HrkSite) : Premise :=
  { name := s!"+ HrkCallsOn.{x.label}: the clause's precondition at the entry", stops := [x.entry]
    check := fun c ↦ c.at x.entry fun a ↦ c.onHost fun h ↦
      (if x.preB h c.rcd a then .holds else if x.expect then .fails (hrkRegs a) else vacuousAt a, hrkGhosts c a) }

/-- A premise on the entry `a` and the return `b` of a pair; where the precondition is false and need not hold, `not checked` (vacuous). -/
def HrkSite.atPair (x : HrkSite) (name : String) (f : (_ : Host) → Rec → Stop → Stop → Bool) : Premise :=
  { name := s!"+ HrkCallsOn.{x.label}: {name}", stops := [x.entry, x.ret]
    check := fun c ↦ c.at x.entry fun a ↦ c.at x.ret fun b0 ↦ c.onHost fun h ↦
      let b := b0.keepRseq a
      (if !x.expect && !x.preB h c.rcd a then vacuousAt a
        else verdictOf (f h c.rcd a b) s!"entry: {hrkRegs a}; return: rax {b.reg .rax} rsp {b.reg .rsp} pc {b.pc}", hrkGhosts c a) }

/-- The buffer of the call, as the regions `G` of its contract. -/
def HrkSite.buffer (x : HrkSite) (a : Stop) : List (BitVec 64 × Nat) :=
  match x.lib with
  | "getrandom" => [(a.reg .rdi, (a.reg .rsi).toNat)]
  | "syscall" => [(a.reg .rsi, (a.reg .rdx).toNat)]
  | "read" => [(a.reg .rsi, (a.reg .rdx).toNat)]
  | _ => []

/-- The count that the call may return. -/
def HrkSite.count (x : HrkSite) (a : Stop) : Nat :=
  match x.lib with
  | "getrandom" => (a.reg .rsi).toNat
  | _ => (a.reg .rdx).toNat

/-- **The premises of one call pair.** -/
def HrkSite.premises (x : HrkSite) : List Premise :=
  let pre := x.preP
  let back := x.atPair "the return of the call: pc and RSP + 8, DF clear" fun _ _ a b ↦ backB a b && dfB b
  if x.lib == "__errno_location" then
    [pre, back,
     x.atPair "NoEffectPost, RAX = e (e := RAX), ErrnoOwned, df" fun h R a b ↦ letI : Host := h; errnoPostB R a b libStackW2 (b.reg .rax)]
  else
    [pre, back,
     x.atPair "RtPost, NoGift, live blocks, HoleKept: the runtime's state (not rt.Inv σ')" fun h R a b ↦ letI : Host := h
       savedB a b && keptOffB a b (inOwnB R a) && rtPreB R b 0 && noGiftB R a b && sameThreadsB a b && sameLiveB a b && fits b.dataRegions && holeB b,
     x.atPair "RtPost: memory outside the runtime's, the scratch stack, the buffer, the unmapped, is as it was" fun h R a b ↦ letI : Host := h
       rtSameOutsideB R a b libStackW2 (x.buffer a)] ++
    (if x.lib == "open64" then [] else [x.atPair "CountOk (V is True)" fun _ _ a b ↦ countOkB (x.count a) b])

/-- The functions of the pinned code that hold the call sites. -/
def hrkFn : String := "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux19hashmap_random_keys"
def perfCoresFn : String := "_RNvNtCsbEINLP2WzYj_8parallel8topology10perf_cores"
def bufCapFn : String := "_RNvNtCs8ZKwes1zzDd_3std2fs24buffer_capacity_required"
def smallCFn : String := "_RINvNtNtNtCs8ZKwes1zzDd_3std3sys7helpers14small_c_string24run_with_cstr_allocatingNtNtNtB6_2fs4unix8FileAttrEB8_"
def openCFn : String := "_RNvMsi_NtNtNtCs8ZKwes1zzDd_3std3sys2fs4unixNtB5_4File6open_c"
def cgroupsFn : String := "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys6thread4unix7cgroups15find_mountpoint"
def metadataFn : String := "_RNvNtNtCs8ZKwes1zzDd_3std3sys2fs8metadata"
def readEndFn : String := "_RINvNtNtCsgFX3jaOk65H_5alloc2io4read19default_read_to_endRNtNtCs8ZKwes1zzDd_3std2fs4FileEBY_"
def readStrFn : String := "_RNvNvNtCs8ZKwes1zzDd_3std2fs14read_to_string5inner"
def statxFn : String := "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys2fs4unix9try_statx"
def fsWriteFn : String := "_RINvNtCs8ZKwes1zzDd_3std2fs5writeRNtNtCsgFX3jaOk65H_5alloc6string6StringBw_ECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"
def stderrFn : String := "_RNvYNtNtNtNtCs8ZKwes1zzDd_3std3sys5stdio4unix6StderrNtNtNtCskADBYZwJmSU_4core2io5write5Write9write_allBa_"

/-- **Each call of the five functions in the pinned code** (`record.py --calls SYM`): the contracts of `HrkCallsOn` are for every call of the execution, not only those of `hashmap_random_keys`. `getrandom` is called through the pointer in RCX (`hashmap_random_keys@32`), `open64` through RBX (`File::open_c@94`). The calls of `syscall` that are not `getrandom`'s (futex) fail `syscall`'s precondition (`RDI = 318`). -/
def hrkSites : List HrkSite := [
  ⟨hrkFn, "hashmap_random_keys", 32, "getrandom"⟩,
  ⟨hrkFn, "hashmap_random_keys", 67, "syscall"⟩,
  ⟨openCFn, "File::open_c", 94, "open64"⟩,
  ⟨hrkFn, "hashmap_random_keys", 35, "__errno_location"⟩,
  ⟨hrkFn, "hashmap_random_keys", 70, "__errno_location"⟩,
  ⟨hrkFn, "hashmap_random_keys", 123, "__errno_location"⟩,
  ⟨perfCoresFn, "perf_cores", 617, "__errno_location"⟩,
  ⟨bufCapFn, "buffer_capacity_required", 49, "__errno_location"⟩,
  ⟨bufCapFn, "buffer_capacity_required", 60, "__errno_location"⟩,
  ⟨smallCFn, "run_with_cstr_allocating", 83, "__errno_location"⟩,
  ⟨openCFn, "File::open_c", 97, "__errno_location"⟩,
  ⟨cgroupsFn, "find_mountpoint", 157, "__errno_location"⟩,
  ⟨metadataFn, "fs::metadata", 143, "__errno_location"⟩,
  ⟨readEndFn, "default_read_to_end", 171, "__errno_location"⟩,
  ⟨readStrFn, "read_to_string::inner", 173, "__errno_location"⟩,
  ⟨readStrFn, "read_to_string::inner", 312, "__errno_location"⟩,
  ⟨statxFn, "try_statx", 115, "__errno_location"⟩,
  ⟨fsWriteFn, "fs::write", 154, "__errno_location"⟩,
  ⟨stderrFn, "Stderr::write_all", 37, "__errno_location"⟩,
  ⟨hrkFn, "hashmap_random_keys", 141, "read"⟩,
  ⟨cgroupsFn, "find_mountpoint", 154, "read"⟩,
  ⟨readEndFn, "default_read_to_end", 168, "read"⟩,
  ⟨readStrFn, "read_to_string::inner", 309, "read"⟩]

/-- Each stop of each pair. -/
def hrkStops : List StopReq := hrkSites.flatMap HrkSite.stops

/-- **One `e` for the calls of `__errno_location` of a run**: the thread's `errno` is one address (`ErrnoLocationSpec rt S e` has one `e`). -/
def errnoOne : Premise :=
  let sites := hrkSites.filter (·.lib == "__errno_location")
  { name := "+ HrkCallsOn.__errno_location: one e for the calls of the run", stops := sites.map (·.ret)
    check := fun c ↦
      let rs := sites.filterMap fun x ↦ (c.stop x.ret).map fun b ↦ (x.label, b.reg .rax, b.thread.fsBase)
      match rs with
      | [] => (.notReached (sites.map (·.ret)), "")
      | (_, e, _) :: _ => (verdictOf (rs.all fun (_, e', _) ↦ e' == e) s!"{rs.map fun (l, e, t) ↦ (l, e.toNat, t)}", s!"e := {e.toNat}") }

/-- **`PathMaskAt b.m0.dmem`** at the stop `call`: the 16 bytes at `.LCPI1124_0` are the constant (`pathMask_of`). -/
def pathMaskPremise (stop name : String) : Premise :=
  atHost stop name (fun h s ↦ letI : Host := h; pathMaskB s)
    (fun h s ↦ letI : Host := h
      let a := (Kraken.label! ".LCPI1124_0").toBitVec
      s!"the bytes at {a.toNat}: {(List.range 16).map fun i ↦ (byteAt s.dataRegions (a + BitVec.ofNat 64 i).toNat).map UInt8.toNat}")

/-- Every pair's premises, and `errnoOne`. -/
def hrkPremises : List Premise := hrkSites.flatMap HrkSite.premises ++ [errnoOne]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
