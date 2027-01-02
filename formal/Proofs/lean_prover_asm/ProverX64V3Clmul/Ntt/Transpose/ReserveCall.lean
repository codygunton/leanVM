module

public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverX64V3Clmul.Runtime.ReservePcsSeg
public import ProverAsm.Runtime.X64.CallRule
import ProverX64V3Clmul.Ntt.Transpose.Facts
import ProverX64V3Clmul.Trace.Common
import ProverAsm.Runtime.BarFix
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac
public import ProverAsm.Runtime.X64.CallRule

/-!
# `do_reserve_and_handle` of `pcs` on `Vec<Line>`, as one call

`reserve_linesTo` is the call with its stops named. `reserve_lines` is the contract that `transpose_lane_major`'s closure
takes on the dispatcher's thread (`ReserveLinesSpec`). Both are from the contracts of `posix_memalign`, `memcpy` and `free`. The runs between these calls are
`ReservePcsSeg`'s, the ones that a claim uses, here for the plain machine (`Conf.all`).

`Way` is what holds from the entry to a point of the run: the runtime's state, and what may have changed since the
entry. `Way.write` takes it over a piece of the code, `Way.call` over a call of the library.
-/

namespace ProverX64V3Clmul.Ntt.Transpose.ReserveCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace (apart_of_not_inRange)
open ReservePcsSeg (growCalls Res Room Start Mid AtMemalign AtFree Copy Acc Span W8)

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- **From the entry `m0` to the memory `d`**, with `S` bytes of stack, the runtime from `σ` to `σ'`: the run writes the
stack, `G`, and `B`, the old block, which the library may take back and unmap. -/
structure Way (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (G B : BitVec 64 → Prop) (σ' : RtState)
    (d : DataMem) : Prop where
  inv : rt.Inv σ' d
  live : LiveApart σ' d
  got : GotSlots σ' d
  thr : SameThreads σ σ'
  kept : KeptOff (fun p => σ.own p ∨ B p) m0.dmem d
  same : SameOutside m0.dmem d fun p => σ.own p ∨ scratch m0 S p ∨ G p ∨ B p ∨ (m0.dmem.get? p).isNone
  own : ∀ p, σ'.own p → σ.own p ∨ B p ∨ (m0.dmem.get? p).isNone
  hole : ∀ p, InHole p → (m0.dmem.get? p).isNone → (d.get? p).isNone

/-- The call as `ReservePcsSeg` has it. -/
def resCall (m0 : MachineData) (h : VecHdr) : Res :=
  ⟨rspOf m0 - 128#64, reg m0 .rdi, (retOf m0).toBitVec, h.cap, h.ptr, reg m0⟩

/-- The capacity and the pointer. -/
abbrev Gd (m0 : MachineData) (p : BitVec 64) : Prop := InRange (reg m0 .rdi) 16 p

/-- The old block. -/
abbrev Bd (h : VecHdr) (p : BitVec 64) : Prop := InRegions (h.block lineBytes) p

end

end

public section

section
variable [Host] {rt : Runtime} {S Sa : Nat} {σ σ1 σ2 : RtState} {m0 m m' : MachineData}
  {G B : BitVec 64 → Prop} {d d' : DataMem} {p : BitVec 64}

theorem Way.start (h : RtPre rt S σ m0) : Way rt S σ m0 G B σ m0.dmem :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, ⟨rfl, rfl⟩, fun _ _ h => h, fun _ _ => rfl, fun _ h => .inl h, fun _ _ h => h⟩

theorem Way.some (w : Way rt S σ m0 G B σ1 d) (hm : (m0.dmem.get? p).isSome) (ho : ¬ σ.own p) (hb : ¬ B p) :
    (d.get? p).isSome := w.kept p (fun h => h.elim ho hb) hm

theorem Way.free (w : Way rt S σ m0 G B σ1 d) (hm : (m0.dmem.get? p).isSome) (ho : ¬ σ.own p) (hb : ¬ B p) :
    ¬ σ1.own p := fun h => (w.own p h).elim ho fun h => h.elim hb (not_none_of_some hm)

theorem Way.none_of (w : Way rt S σ m0 G B σ1 d) (h : (d.get? p).isNone) :
    σ.own p ∨ B p ∨ (m0.dmem.get? p).isNone := by
  by_cases ho : σ.own p
  · exact .inl ho
  by_cases hb : B p
  · exact .inr (.inl hb)
  refine .inr (.inr ?_)
  cases e : m0.dmem.get? p with
  | none => rfl
  | some v => exact absurd h (not_none_of_some (w.some (by rw [e]; rfl) ho hb))

/-- **Over a piece of the code**, which writes `W`. -/
theorem Way.write (w : Way rt S σ m0 G B σ1 d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hk : Kept d d')
    (hW : ∀ p, W p → ¬ σ1.own p ∧ GotApart p 1 ∧ (d.get? p).isSome ∧
      (σ.own p ∨ scratch m0 S p ∨ G p ∨ B p ∨ (m0.dmem.get? p).isNone)) : Way rt S σ m0 G B σ1 d' where
  inv := rt.inv_frame σ1 _ _ w.inv fun p hp => hs p fun h => (hW p h).1 hp
  live := ProverX64V3Clmul.Runtime.LiveApart.of_kept w.live hk
  got := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside w.got hs fun l hl i hi h =>
    (hW _ h).2.1 l hl i hi (by simp [InRange])
  thr := w.thr
  kept p hp hm := hk p (w.kept p hp hm)
  same p hp := (hs p fun h => hp (hW p h).2.2.2).trans (w.same p hp)
  own := w.own
  hole p h1 h2 := by
    have h3 := w.hole p h1 h2
    rw [hs p fun h => not_none_of_some (hW p h).2.2.1 h3]
    exact h3

/-- **Over a call of the library**, given `Gc`, which may unmap `Rc`. -/
theorem Way.call (w : Way rt S σ m0 G B σ1 m.dmem) {Gc Rc : BitVec 64 → Prop}
    (hp : RtPostRel rt Sa σ1 σ2 Gc Rc m m') (hstk : ∀ p, scratch m Sa p → scratch m0 S p)
    (hG : ∀ p, Gc p → scratch m0 S p ∨ B p) (hR : ∀ p, Rc p → B p)
    (hown : ∀ p, σ2.own p → σ1.own p ∨ B p ∨ (m.dmem.get? p).isNone) (hh : HoleKept m m') :
    Way rt S σ m0 G B σ2 m'.dmem where
  inv := hp.2.1
  live := hp.2.2.1
  got := hp.2.2.2.2.2.1
  thr := ProverAsm.Runtime.SameThreads.trans w.thr hp.2.2.2.2.2.2
  kept p hn hm := hp.1.2 p (fun h => h.elim (w.free hm (fun h => hn (.inl h)) fun h => hn (.inr h))
    fun h => hn (.inr (hR p h))) (w.kept p hn hm)
  same p hn := by
    refine (hp.2.2.2.1 p ?_).trans (w.same p hn)
    have up : σ.own p ∨ B p ∨ (m0.dmem.get? p).isNone → False := fun h => hn (h.imp_right fun h => .inr (.inr h))
    rintro (h | h | h | h)
    · exact up (w.own p h)
    · exact hn (.inr (.inl (hstk p h)))
    · exact (hG p h).elim (fun h => hn (.inr (.inl h))) fun h => up (.inr (.inl h))
    · exact up (w.none_of h)
  own p h := (hown p h).elim (w.own p) fun h => h.elim (fun h => .inr (.inl h)) w.none_of
  hole p h1 h2 := hh p h1 (w.hole p h1 h2)

end

/-! ## The entry -/

section
variable [Host] {rt : Runtime} {S Sa : Nat} {σ σ1 : RtState} {h : VecHdr} {m0 m : MachineData} {d : DataMem}
  {p : BitVec 64}

omit [Host] in
theorem base_toNat (h0 : S ≤ (rspOf m0).toNat) (hS : Sa + 128 ≤ S) :
    (rspOf m0 - 128#64).toNat = (rspOf m0).toNat - 128 :=
  FinishGrow.rsp_sub (x := rspOf m0) (n := 128) (by omega)

/-- **The stack's bytes**: data memory, none of the runtime's, off the capacity and the pointer, off the old block, off
the GOT slots. -/
theorem stack_ok (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hs : scratchRet m0 S p) :
    (m0.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ Gd m0 p ∧ ¬ Bd h p ∧ GotApart p 1 := by
  obtain ⟨-, hRt, -, -, -, -, ⟨hnw, hap⟩, -, -⟩ := I
  obtain ⟨hap1, hap'⟩ := List.pairwise_cons.mp hap
  obtain ⟨hap2, -⟩ := List.pairwise_cons.mp hap'
  have n2 := hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨BarFix.mapped hRt.1.2.2 hs, hRt.2.2.2.1 p hs, fun hg => ?_, fun ⟨r, hr, hin⟩ => ?_, fun l hl i hi hx => ?_⟩
  · exact not_both_of_apart (hap1 _ List.mem_cons_self) (hnw _ List.mem_cons_self) n2 hg hs
  · exact not_both_of_apart (hap2 r hr) n2 (hnw r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) hs hin
  · exact hRt.2.2.2.2.2 l hl i hi (by rw [BarFix.one hx]; exact hs)

/-- **The capacity's and the pointer's bytes.** -/
theorem cell_ok (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hs : Gd m0 p) :
    (m0.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ Bd h p ∧ GotApart p 1 := by
  obtain ⟨-, -, ⟨hc, hp⟩, -, -, -, ⟨hnw, hap⟩, hno, hg⟩ := I
  obtain ⟨hap1, -⟩ := List.pairwise_cons.mp hap
  refine ⟨?_, hno p ⟨_, List.mem_singleton_self _, hs⟩, fun ⟨r, hr, hin⟩ => ?_, fun l hl i hi hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hnw _ List.mem_cons_self) hs
    by_cases h8 : i < 8
    · exact (W8.of_wordAt hc).mapped i h8
    · have := (W8.of_wordAt hp).mapped (i - 8) (by omega)
      rwa [show reg m0 .rdi + 8#64 + BitVec.ofNat 64 (i - 8) = reg m0 .rdi + BitVec.ofNat 64 i by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add,
          show 8 + (i - 8) = i by omega]] at this
  · exact not_both_of_apart (hap1 r (List.mem_cons_of_mem _ hr)) (hnw _ List.mem_cons_self)
      (hnw r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) hs hin
  · exact hg l hl i hi (by rw [BarFix.one hx]; exact hs)

/-- **The old block's bytes**: data memory, none of the runtime's. -/
theorem old_ok (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hs : Bd h p) :
    (m0.dmem.get? p).isSome ∧ ¬ σ.own p := by
  obtain ⟨-, hRt, -, -, hbl, -⟩ := I
  obtain ⟨r, hr, hin⟩ := hs
  obtain ⟨h1, h2, h3⟩ := hbl r hr
  refine ⟨BarFix.mapped h2 hin, ?_⟩
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange h3 hin
  exact hRt.2.2.1.1 r h1 i hi

/-- **The frames' bytes are on the stack**: `o` bytes above `base`. -/
theorem frame_stack (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hS : Sa + 128 ≤ S) {o : Nat}
    (ho : o < 136) : scratchRet m0 S (rspOf m0 - 128#64 + BitVec.ofNat 64 o) := by
  obtain ⟨h0, h1, -⟩ := I.2.1.1
  have hb := base_toNat h0 hS
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [FinishGrow.rsp_sub h0]; omega), FinishGrow.rsp_sub h0,
    toNat_add_ofNat _ _ (by rw [hb]; omega), hb]
  omega

/-- The bytes that a callee may write are on the stack. -/
theorem low_stack (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hS : Sa + 128 ≤ S) {n : Nat}
    (hn : n ≤ Sa + 128) (hp : InRange (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa) n p) : scratch m0 S p := by
  obtain ⟨h0, h1, -⟩ := I.2.1.1
  have hb := base_toNat h0 hS
  have hl : (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa).toNat = (rspOf m0).toNat - 128 - Sa := by
    rw [FinishGrow.rsp_sub (by rw [hb]; omega), hb]
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by rw [hl]; omega), hl] at hp
  rw [NativeRustcX64.Sym.inRange_iff (by rw [FinishGrow.rsp_sub h0]; omega), FinishGrow.rsp_sub h0]
  omega

omit [Host] in
theorem scratch_ret [Kraken.Labels] (hp : scratch m S p) : scratchRet m S p :=
  Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)

omit [Host] in
/-- `Span` as a range. -/
theorem span_range {a : BitVec 64} {lo hi n : Nat} (hp : Span a lo hi p) (hn : hi ≤ n) : InRange a n p := by
  obtain ⟨o, -, h2, rfl⟩ := hp
  exact inRange_self (by omega)

omit [Host] in
/-- Byte `o` of the frames is in the stack of a call at them. -/
theorem in_stack {x o : Nat} (h0 : S ≤ x) (hS : Sa + 128 ≤ S) (ho : o < 128) :
    x - 128 - Sa ≤ x - 128 + o ∧ x - 128 + o < x - 128 - Sa + (Sa + 128) := by
  omega

/-- **The library's precondition**, at a call 128 bytes below the entry's RSP. -/
theorem Way.pre (w : Way rt S σ m0 (Gd m0) (Bd h) σ1 m.dmem)
    (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hS : Sa + 128 ≤ S)
    (hr : rspOf m = rspOf m0 - 128#64) : RtPre rt Sa σ1 m := by
  obtain ⟨h0, h1, -⟩ := I.2.1.1
  have hb := base_toNat h0 hS
  have low : ∀ p, scratchRet m Sa p → scratchRet m0 S p := fun p hp =>
    scratch_ret (low_stack I hS (n := Sa + 8) (by omega) (by unfold scratchRet at hp; rwa [hr] at hp))
  refine ⟨⟨by rw [hr, hb]; omega, by rw [hr, hb]; omega, fun i hi => ?_⟩, w.inv, w.live, fun p hp => ?_, w.got,
    fun l hl i hi hx => ?_⟩
  · obtain ⟨k1, k2, -, k4, -⟩ := stack_ok I (low _ (inRange_self hi))
    exact w.some k1 k2 k4
  · obtain ⟨k1, k2, -, k4, -⟩ := stack_ok I (low _ hp)
    exact w.free k1 k2 k4
  · exact I.2.1.2.2.2.2.2 l hl i hi (low _ hx)

/-- **Where the run's own bytes are**, at each point of the run. -/
theorem Way.room (w : Way rt S σ m0 (Gd m0) (Bd h) σ1 d) (I : ReservePreFor lineBytes lineBytes true rt S σ h m0)
    (hS : Sa + 128 ≤ S) : Room (resCall m0 h) d := by
  obtain ⟨h0, h1, -⟩ := I.2.1.1
  have hb := base_toNat h0 hS
  have hnw : NoWrap (rspOf m0 - 128#64) 136 := by unfold NoWrap; omega
  have hcn : NoWrap (reg m0 .rdi) 16 := I.2.2.2.2.2.2.1.1 _ List.mem_cons_self
  refine ⟨fun i hi => ?_, hnw, fun i hi => ?_, hcn, ?_, fun l hl => ?_⟩
  · obtain ⟨k1, k2, -, k4, -⟩ := stack_ok I (frame_stack I hS hi)
    exact w.some k1 k2 k4
  · obtain ⟨k1, k2, k3, -⟩ := cell_ok I (p := reg m0 .rdi + BitVec.ofNat 64 i) (inRange_self hi)
    exact w.some k1 k2 k3
  · exact apart_of_not_inRange (by omega) (by omega) fun i hi hin =>
      (stack_ok I (frame_stack I hS hi)).2.2.1 hin
  · have hl' : l ∈ runtimeSyms :=
      (show ∀ l ∈ ReservePcsSeg.got3, l ∈ runtimeSyms by decide) l hl
    obtain ⟨g1, g2, -⟩ := w.got.1 l hl'
    refine ⟨?_, g2, apart_of_not_inRange (by omega) (by omega) fun i hi hin => ?_⟩
    · have := W8.of_wordAt g1
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · obtain ⟨j, hj, e⟩ := Fragment.off_of_inRange g2 hin
      exact (stack_ok I (frame_stack I hS hi)).2.2.2.2 l hl' j hj (by
        show InRange ((resCall m0 h).base + BitVec.ofNat 64 i) 1 _
        rw [e]
        exact BarFix.self _)

/-- Every byte is the plain machine's. -/
theorem acc_all {x : Res} (h : x.base.toNat % 16 = 8) : Acc Conf.all x :=
  ⟨h, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ => trivial⟩

/-- RSP is aligned at the calls. -/
theorem res_al (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) : (resCall m0 h).base.toNat % 16 = 8 := by
  have := I.1.align
  show (rspOf m0 - 128#64).toNat % 16 = 8
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The run keeps the C library's fixed bytes: what it writes is not the runtime's. -/
theorem acc_fix (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hS : Sa + 128 ≤ S) : Acc (Conf.fix rt) (resCall m0 h) :=
  ⟨res_al I, fun _ hi => ⟨trivial, fun _ hb => (stack_ok I (frame_stack I hS hi)).2.1 (hb _ _ I.2.1.2.1).1⟩,
    fun _ hi => ⟨trivial, fun _ hb => (cell_ok I (inRange_self hi)).2.1 (hb _ _ I.2.1.2.1).1⟩, fun _ _ _ _ => trivial⟩

/-! ## The call of `posix_memalign` -/

/-- **A new block `q` of `n` bytes**, live, with the old blocks: its bytes were the runtime's at the entry, or
unmapped. -/
structure NewLines [Host] (σ σ1 : RtState) (m0 : MachineData) (S n : Nat) (q : BitVec 64) : Prop where
  live : σ1.live = (q, n) :: σ.live
  from_ : ∀ i < n, (σ.own (q + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (q + BitVec.ofNat 64 i)).isNone) ∧
    ¬ scratchRet m0 S (q + BitVec.ofNat 64 i)
  align : q.toNat % lineBytes = 0

/-- **Back from `posix_memalign`** at `m2`, from `m1` at its entry: the runtime at some `σ1`, the frames from offset 24
on as before, the old block as at the entry of `do_reserve_and_handle`, and a new block, or none. -/
structure Got (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (m0 : MachineData) (n : Nat) (m1 m2 : MachineData) :
    Prop where
  regs : ∀ g, calleeSaved g = true → reg m2 g = reg m1 g
  df : m2.df = false
  high : ∀ o, 24 ≤ o → o < 136 → m2.dmem.get? (rspOf m0 - 128#64 + BitVec.ofNat 64 o) =
    m1.dmem.get? (rspOf m0 - 128#64 + BitVec.ofNat 64 o)
  old : ∀ p, Bd h p → m2.dmem.get? p = m0.dmem.get? p
  res : ∃ σ1, Way rt S σ m0 (Gd m0) (Bd h) σ1 m2.dmem ∧ ((reg m2 .rax).setWidth 32 ≠ 0#32 ∧ Host.refuses ∨
    (reg m2 .rax).setWidth 32 = 0#32 ∧ ∃ q, W8 m2.dmem (rspOf m0 - 128#64 + 16#64) q ∧ NewLines σ σ1 m0 S n q)

/-- **The call of `posix_memalign`.** -/
theorem memalign_call (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hpm : PosixMemalignSpec rt Sa)
    (hS : Sa + 128 ≤ S) {k kf i : Nat} {nc v : BitVec 64} {s1 : MachineState} (hnc : 0 < nc.toNat)
    (A : AtMemalign (resCall m0 h) k kf i nc v m0.dmem s1) :
    Eventually (step1 Host.exe) (fun s2 => s2.pc = Host.addrOf (kf + i) ∧ rspOf s2.data = rspOf m0 - 128#64 + 8#64 ∧
      Got rt S σ h m0 (64 * nc.toNat) s1.data s2.data) s1 := by
  obtain ⟨h0, h1, -⟩ := I.2.1.1
  have hb := base_toNat h0 hS
  have hrsp : rspOf s1.data = rspOf m0 - 128#64 := A.rsp
  have hrdi : reg s1.data .rdi = rspOf m0 - 128#64 + 16#64 := A.rdi
  have hsame : SameOutside m0.dmem s1.data.dmem (Span (rspOf m0 - 128#64) 0 128) := A.same
  have w1 : Way rt S σ m0 (Gd m0) (Bd h) σ s1.data.dmem := (Way.start I.2.1).write hsame A.kept fun p hp => by
    obtain ⟨o, -, ho, rfl⟩ := hp
    obtain ⟨k1, k2, -, -, k5⟩ := stack_ok I (frame_stack I hS (o := o) (by omega))
    refine ⟨k2, k5, k1, .inr (.inl ?_)⟩
    have : InRange (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa) (Sa + 128) (rspOf m0 - 128#64 + BitVec.ofNat 64 o) := by
      have hl : (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa).toNat = (rspOf m0).toNat - 128 - Sa := by
        rw [FinishGrow.rsp_sub (by rw [hb]; omega), hb]
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hl]; omega), hl, toNat_add_ofNat _ _ (by rw [hb]; omega), hb]
      omega
    exact low_stack I hS (Nat.le_refl _) this
  -- the out word is in the frame
  have out : ∀ i < 8, reg s1.data .rdi + BitVec.ofNat 64 i = rspOf m0 - 128#64 + BitVec.ofNat 64 (16 + i) :=
    fun i _ => by
      rw [hrdi, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ProverAsm.Runtime.add_ofNat_add]
  have hon : NoWrap (reg s1.data .rdi) 8 := by
    unfold NoWrap
    rw [hrdi, toNat_add_ofNat _ 16 (by rw [hb]; omega), hb]
    omega
  have outs : ∀ p, InRange (reg s1.data .rdi) 8 p → ∃ i < 8, p = rspOf m0 - 128#64 + BitVec.ofNat 64 (16 + i) :=
    fun p hp => by
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hon hp
      exact ⟨i, hi, out i hi⟩
  have low : ∀ p, scratch s1.data Sa p → scratch m0 S p := fun p hp =>
    low_stack I hS (n := Sa) (by omega) (by unfold scratch at hp; rwa [hrsp] at hp)
  -- a byte `o` of the frames is not below them
  have above : ∀ o, o < 136 → 8 ≤ o → ¬ scratchRet s1.data Sa (rspOf m0 - 128#64 + BitVec.ofNat 64 o) :=
    fun o ho h8 hx => by
      have hl : (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa).toNat = (rspOf m0).toNat - 128 - Sa := by
        rw [FinishGrow.rsp_sub (by rw [hb]; omega), hb]
      unfold scratchRet at hx
      rw [hrsp, NativeRustcX64.Sym.inRange_iff (by rw [hl]; omega), hl, toNat_add_ofNat _ _ (by rw [hb]; omega),
        hb] at hx
      omega
  have hrdx : (reg s1.data .rdx).toNat = 64 * nc.toNat := A.rdx
  have run := hpm σ s1.data ⟨⟨w1.pre I hS hrsp, ⟨6, by decide, by rw [A.rsi]; rfl⟩, fun i hi => ?_, hon,
    fun i hi => ?_, fun l hl i hi hx => ?_, by rw [hrdx]; omega⟩, (by call_rule A.mid.df)⟩
  rotate_left
  · rw [out i hi]
    obtain ⟨k1, k2, -, k4, -⟩ := stack_ok I (frame_stack I hS (o := 16 + i) (by omega))
    exact w1.some k1 k2 k4
  · rw [out i hi]
    exact ⟨(stack_ok I (frame_stack I hS (o := 16 + i) (by omega))).2.1, above _ (by omega) (by omega)⟩
  · obtain ⟨j, hj, e⟩ := outs _ hx
    exact (stack_ok I (frame_stack I hS (o := 16 + j) (by omega))).2.2.2.2 l hl i hi (by rw [← e]; exact BarFix.self _)
  rw [← show s1 = ⟨s1.data, Kraken.label! "posix_memalign"⟩ by rw [← A.pc]] at run
  refine run.mono fun s2 ⟨hpc, hsp, ⟨σ1, hcase, hhk⟩, hdf⟩ => ⟨hpc.trans A.ret, by rw [hsp, hrsp], ?_⟩
  -- what the contract says of the memory and the runtime, with or without a block
  have fin : ∀ Gc : BitVec 64 → Prop, (∀ p, Gc p → InRange (reg s1.data .rdi) 8 p) →
      RtPost rt Sa σ σ1 Gc s1.data s2.data → (∀ p, σ1.own p → σ.own p ∨ (s1.data.dmem.get? p).isNone) →
      ((reg s2.data .rax).setWidth 32 ≠ 0#32 ∧ Host.refuses ∨ (reg s2.data .rax).setWidth 32 = 0#32 ∧
        ∃ q, W8 s2.data.dmem (rspOf m0 - 128#64 + 16#64) q ∧ NewLines σ σ1 m0 S (64 * nc.toNat) q) →
      Got rt S σ h m0 (64 * nc.toNat) s1.data s2.data := fun Gc hG hp hown hr => by
    have keep : ∀ p, (s1.data.dmem.get? p).isSome → ¬ σ.own p → ¬ scratch s1.data Sa p →
        ¬ InRange (reg s1.data .rdi) 8 p → s2.data.dmem.get? p = s1.data.dmem.get? p := fun p k1 k2 k3 k4 =>
      hp.2.2.2.1 p fun hx => hx.elim k2 fun hx => hx.elim k3 fun hx => hx.elim (fun hx => k4 (hG p hx))
        (not_none_of_some k1)
    refine ⟨hp.1.1, hdf, fun o h24 ho => ?_, fun p hx => ?_, σ1, w1.call hp low (fun p hx => ?_)
      (fun _ hx => hx.elim) (fun p hx => (hown p hx).imp_right .inr) hhk, hr⟩
    · obtain ⟨k1, k2, -, k4, -⟩ := stack_ok I (frame_stack I hS ho)
      refine keep _ (w1.some k1 k2 k4) k2 (fun hx => above o ho (by omega) (scratch_ret hx)) fun hx => ?_
      obtain ⟨j, hj, e⟩ := outs _ hx
      have := ReservePcsSeg.off_inj (by omega) (by omega) e
      omega
    · obtain ⟨k1, k2⟩ := old_ok I hx
      have off : ∀ p, scratchRet m0 S p → Bd h p → False := fun p h1 h2 => (stack_ok I h1).2.2.2.1 h2
      have h1 : s1.data.dmem.get? p = m0.dmem.get? p := hsame p fun ⟨o, _, ho, e⟩ =>
        off p (by rw [e]; exact frame_stack I hS (by omega)) hx
      refine (keep p (by rw [h1]; exact k1) k2 (fun hy => off p (scratch_ret (low p hy)) hx) fun hy => ?_).trans h1
      obtain ⟨j, hj, e⟩ := outs _ hy
      exact off p (by rw [e]; exact frame_stack I hS (by omega)) hx
    · obtain ⟨j, hj, e⟩ := outs _ (hG p hx)
      rw [e]
      refine .inl (low_stack I hS (Nat.le_refl _) ?_)
      have hl : (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa).toNat = (rspOf m0).toNat - 128 - Sa := by
        rw [FinishGrow.rsp_sub (by rw [hb]; omega), hb]
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hl]; omega), hl, toNat_add_ofNat _ _ (by rw [hb]; omega), hb]
      exact in_stack h0 hS (by omega)
  rcases hcase with ⟨hz, q, hp, hng, hw, hH, hal, hlv⟩ | ⟨hz, hp, -, hr'⟩
  · refine fin _ (fun _ h => h) hp hng (.inr ⟨hz, q, ?_, ?_⟩)
    · have := W8.of_wordAt hw
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, hrdi] at this
    · rw [hrdx] at hH hlv
      have fr : ∀ i < 64 * nc.toNat,
          σ.own (q + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (q + BitVec.ofNat 64 i)).isNone := fun i hi =>
        (hH.2.2 i hi).1.imp_right fun hx => hx.elim (fun hx => by
          cases e : m0.dmem.get? (q + BitVec.ofNat 64 i) with
          | none => rfl
          | some v => exact absurd hx (not_none_of_some (A.kept _ (by rw [e]; rfl)))) False.elim
      refine ⟨hlv, fun i hi => ⟨fr i hi, fun hx => ?_⟩, by rw [A.rsi] at hal; exact hal⟩
      obtain ⟨k1, k2, -⟩ := stack_ok I hx
      exact (fr i hi).elim k2 (not_none_of_some k1)
  · exact fin (fun _ => False) (fun _ h => h.elim) hp
      (fun p hx => (hp.2.2.2.2.1 p hx).imp_right fun hx => hx.resolve_right id) (.inl ⟨hz, hr'⟩)

/-! ## The end -/

omit [Host] in
/-- The block of `n` lines, `n` not 0. -/
theorem block_pos {c q : BitVec 64} (hc : 0 < c.toNat) :
    (⟨c, q⟩ : VecHdr).block lineBytes = [(q, 64 * c.toNat)] := by
  unfold VecHdr.block
  refine ite_eq_right fun e => ?_
  have e : c = 0 := e
  rw [e] at hc
  exact absurd hc (by decide)

/-- **The contract's return** from the last call of the library, where the memory is `d` and the runtime at `σ1`: the
new block `q` holds the old lines and has the old block's place. -/
theorem post_of_done (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hS : Sa + 128 ≤ S) {nc q : BitVec 64}
    {s : MachineState} (w : Way rt S σ m0 (Gd m0) (Bd h) σ1 d)
    (hl : σ1.live = (q, 64 * nc.toNat) :: (h.block lineBytes).foldl List.erase σ.live)
    (hq : ∀ i < 64 * nc.toNat, (σ.own (q + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (q + BitVec.ofNat 64 i)).isNone) ∧
      ¬ scratchRet m0 S (q + BitVec.ofNat 64 i)) (hal : q.toNat % lineBytes = 0)
    (hby : BytesAt d q (bytesOf m0.dmem h.ptr (64 * h.cap.toNat)))
    (n1 : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ nc.toNat) (n2 : h.cap.toNat ≤ nc.toNat) (n3 : 4 ≤ nc.toNat)
    (n4 : 64 * nc.toNat + 64 ≤ 2 ^ 63)
    (R : ReservePcsSeg.Done (resCall m0 h) nc q d s) :
    s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ ReservePostFor lineBytes lineBytes rt S σ h m0 s.data := by
  have hsame : SameOutside d s.data.dmem fun a => Span (rspOf m0 - 128#64) 88 112 a ∨ Span (reg m0 .rdi) 0 16 a :=
    R.same
  -- a byte of the new block is on no stack and not in the cell
  have hqc : ∀ i < 64 * nc.toNat, ¬ Gd m0 (q + BitVec.ofNat 64 i) := fun i hi hx => by
    obtain ⟨k1, k2, -⟩ := cell_ok I hx
    exact (hq i hi).1.elim k2 (not_none_of_some k1)
  have w' : Way rt S σ m0 (Gd m0) (Bd h) σ1 s.data.dmem := w.write hsame R.kept fun p hp => by
    rcases hp with ⟨o, h1, h2, rfl⟩ | hp
    · obtain ⟨k1, k2, -, k4, k5⟩ := stack_ok I (frame_stack I hS (o := o) (by omega))
      obtain ⟨h0, h1', -⟩ := I.2.1.1
      have hb := base_toNat h0 hS
      refine ⟨w.free k1 k2 k4, k5, w.some k1 k2 k4, .inr (.inl ?_)⟩
      unfold scratch
      rw [NativeRustcX64.Sym.inRange_iff (by rw [FinishGrow.rsp_sub h0]; omega), FinishGrow.rsp_sub h0,
        toNat_add_ofNat _ _ (by rw [hb]; omega), hb]
      omega
    · have hg : Gd m0 p := span_range hp (Nat.le_refl _)
      obtain ⟨k1, k2, k3, k4⟩ := cell_ok I hg
      exact ⟨w.free k1 k2 k3, k4, w.some k1 k2 k3, .inr (.inr (.inl hg))⟩
  have hb : (⟨nc, q⟩ : VecHdr).block lineBytes = [(q, 64 * nc.toNat)] := block_pos (by omega)
  have hlq : (q, 64 * nc.toNat) ∈ σ1.live := by rw [hl]; exact List.mem_cons_self
  obtain ⟨l1, l2, -⟩ := w'.live.2.2 _ hlq
  obtain ⟨hnw, hap⟩ := I.2.2.2.2.2.2.1
  refine ⟨R.pc.trans (Int64.ofBitVec_toBitVec _), R.rsp.trans ?_, σ1, ⟨nc, q⟩,
    ⟨⟨R.sv, w'.kept⟩, w'.inv, w'.live, w'.same.mono fun p hp => ?_, fun p hp => ?_, w'.got, w'.thr⟩,
    ⟨R.cap.wordAt, R.ptr.wordAt⟩, n1, by show 64 * nc.toNat < _; omega, hal, ?_, fun i hi => ?_, by rw [hb]; exact hl,
    .inr ?_, fun p ⟨r, hr, hp⟩ => ?_, ?_, w'.hole, R.df⟩
  · show rspOf m0 - 128#64 + 136#64 = _
    bv_omega
  · rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl (.inl hp)))
    · exact .inr (.inr (.inl (.inr hp)))
    · exact .inr (.inr (.inr hp))
  · rcases w'.own p hp with hp | hp | hp
    · exact .inl hp
    · exact .inr (.inr (.inr hp))
    · exact .inr (.inl hp)
  · rw [hb]
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨hlq, l1, l2⟩
  · have hi' : i < 64 * (reg m0 .rsi).toNat := by simpa [NativeRustcX64.bytesOf, lineBytes] using hi
    have hle : (reg m0 .rsi).toNat ≤ h.cap.toNat := I.2.2.2.1
    have e := hby i (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
    rw [hsame _ fun hx => hx.elim (fun ⟨o, h1, h2, e⟩ =>
      (hq i (by omega)).2 (by rw [e]; exact frame_stack I hS (by omega))) fun hx =>
        hqc i (by omega) (span_range hx (Nat.le_refl _))]
    refine e.trans ?_
    simp [NativeRustcX64.bytesOf]
  · rw [hb]
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨l1, l2, fun i hi => ⟨(hq i hi).1.imp_right .inl, w'.live.1 _ hlq i hi, (hq i hi).2⟩⟩
  · obtain rfl := List.mem_singleton.mp hr
    obtain ⟨k1, k2, k3, -⟩ := cell_ok I hp
    exact w'.free k1 k2 k3
  · rw [hb]
    refine ⟨fun r hr => ?_, List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => ?_)
      (List.pairwise_singleton _ _))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hnw _ List.mem_cons_self
      · exact hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact l2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (List.pairwise_cons.mp hap).1 _ List.mem_cons_self
      · exact apart_of_not_inRange (by omega) (by show 0 < 64 * nc.toNat; omega) hqc
    · obtain rfl := List.mem_singleton.mp hr
      exact apart_of_not_inRange (by show 0 < S + 8; omega) (by show 0 < 64 * nc.toNat; omega) fun i hi =>
        (hq i hi).2

/-! ## The whole call -/

/-- **From the return of `posix_memalign` with a block, for an old capacity that is not 0**, to the return: `memcpy`,
`free` of the old block, and the rest. -/
theorem regrow_call {k kf : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (I : ReservePreFor lineBytes lineBytes true rt S σ h m0) (hcpy : MemcpySpec rt Sa) (hfree : FreeSpec rt Sa)
    (hS : Sa + 128 ≤ S) {nc q : BitVec 64} {s2 : MachineState} (hpc : s2.pc = Host.addrOf (kf + 66))
    (hsp : rspOf s2.data = rspOf m0 - 128#64 + 8#64) (hM : Mid (resCall m0 h) k nc 64#64 64#64 s2.data)
    (hcap : W8 s2.data.dmem (rspOf m0 - 128#64 + 24#64) h.cap) (hc0 : 0 < h.cap.toNat)
    (w2 : Way rt S σ m0 (Gd m0) (Bd h) σ1 s2.data.dmem) (hold : ∀ p, Bd h p → s2.data.dmem.get? p = m0.dmem.get? p)
    (hax : (reg s2.data .rax).setWidth 32 = 0#32) (htmp : W8 s2.data.dmem (rspOf m0 - 128#64 + 16#64) q)
    (N : NewLines σ σ1 m0 S (64 * nc.toNat) q)
    (n1 : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ nc.toNat) (n2 : h.cap.toNat ≤ nc.toNat) (n3 : 4 ≤ nc.toNat)
    (n4 : 64 * nc.toNat + 64 ≤ 2 ^ 63) :
    Eventually (step1 Host.exe) (fun s => s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧
      ReservePostFor lineBytes lineBytes rt S σ h m0 s.data) s2 := by
  obtain ⟨h0, h1, -⟩ := I.2.1.1
  have hb := base_toNat h0 hS
  have hbe : (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa).toNat = (rspOf m0).toNat - 128 - Sa := by
    rw [FinishGrow.rsp_sub (by rw [hb]; omega), hb]
  have hblk : h.block lineBytes = [(h.ptr, 64 * h.cap.toNat)] := block_pos (c := h.cap) (q := h.ptr) hc0
  have hB : ∀ p, InRange h.ptr (64 * h.cap.toNat) p → Bd h p := fun p hp =>
    ⟨_, by rw [hblk]; exact List.mem_singleton_self _, hp⟩
  have hlo : (h.ptr, 64 * h.cap.toNat) ∈ σ.live :=
    (I.2.2.2.2.1 _ (by rw [hblk]; exact List.mem_singleton_self _)).1
  have hlo1 : (h.ptr, 64 * h.cap.toNat) ∈ σ1.live := by rw [N.live]; exact List.mem_cons_of_mem _ hlo
  have hlq : (q, 64 * nc.toNat) ∈ σ1.live := by rw [N.live]; exact List.mem_cons_self
  obtain ⟨a1, a2, a3, a4, -⟩ := w2.live.2.2 _ hlo1
  obtain ⟨b1, b2, b3, -⟩ := w2.live.2.2 _ hlq
  have a2 : h.ptr.toNat + 64 * h.cap.toNat ≤ 2 ^ 64 := a2
  have b2 : q.toNat + 64 * nc.toNat ≤ 2 ^ 64 := b2
  have hd : Apart q (64 * nc.toNat) h.ptr (64 * h.cap.toNat) := by
    have := w2.live.2.1
    unfold LiveDisjoint at this
    rw [N.live] at this
    exact (List.pairwise_cons.mp this).1 _ hlo
  -- the bytes of the new block that the copy writes
  have qi : ∀ p, InRange q (64 * h.cap.toNat) p → ∃ i < 64 * nc.toNat, p = q + BitVec.ofNat 64 i := fun p hp => by
    obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange (show NoWrap q (64 * h.cap.toNat) by unfold NoWrap; omega) hp
    exact ⟨i, by omega, e⟩
  have hR2 := w2.room I hS
  have low : ∀ {n p}, n ≤ Sa + 128 → InRange (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa) n p → scratchRet m0 S p :=
    fun hn hp => scratch_ret (low_stack I hS hn hp)
  have high : ∀ i < Sa + 136, scratchRet m0 S (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa + BitVec.ofNat 64 i) :=
    fun i hi => by
      unfold scratchRet
      rw [NativeRustcX64.Sym.inRange_iff (by rw [FinishGrow.rsp_sub h0]; omega), FinishGrow.rsp_sub h0,
        toNat_add_ofNat _ _ (by rw [hbe]; omega), hbe]
      omega
  have hcopy : Copy (Conf.fix rt) (resCall m0 h) Sa q s2.data.dmem := by
    refine ⟨by show Sa ≤ (rspOf m0 - 128#64).toNat; omega, fun i hi => ?_, Nat.lt_trans a4 (by decide),
      fun i hi => b1 i (show i < 64 * nc.toNat from Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ n2)),
      (by show q.toNat + 64 * h.cap.toNat ≤ _; omega), a1, a2, ?_, ?_, ?_, fun a ha => ?_, fun _ _ => trivial,
      fun a ha b hb => absurd (hb _ _ w2.inv).1 ?_⟩
    · obtain ⟨k1, k2, -, k4, -⟩ := stack_ok I (high i (by omega))
      exact w2.some k1 k2 k4
    · show Apart q (64 * h.cap.toNat) h.ptr (64 * h.cap.toNat)
      unfold Apart at hd ⊢
      omega
    · refine apart_of_not_inRange (by show 0 < 64 * h.cap.toNat; omega) (by omega)
        fun i hi hin => ?_
      obtain ⟨j, hj, e⟩ := qi _ hin
      exact (N.from_ j hj).2 (by rw [← e]; exact high i hi)
    · refine apart_of_not_inRange (by show 0 < 64 * h.cap.toNat; omega) (by omega)
        fun i hi hin => ?_
      exact (stack_ok I (frame_stack I hS hi)).2.2.2.1 (hB _ hin)
    · rcases ha with ha | ha
      · obtain ⟨j, hj, rfl⟩ := qi _ ha
        intro l hl i hi hx
        exact w2.got.2.1 _ hlq l hl i hi (by rw [BarFix.one hx]; exact inRange_self hj)
      · exact (stack_ok I (low (by omega) ha)).2.2.2.2
    · rcases ha with ha | ha
      · obtain ⟨j, hj, rfl⟩ := qi _ ha
        exact w2.live.1 _ hlq j hj
      · obtain ⟨k1, k2, -, k4, -⟩ := stack_ok I (low (by omega) ha)
        exact w2.free k1 k2 k4
  refine Eventually.bindR (Conf.fix_run (ReservePcsSeg.regrow (C := Conf.fix rt) (x := resCall m0 h) hkf hcpy.toCallR hpc
    hsp hM hcap htmp hax b3 hcopy hR2 (acc_fix I hS)) (.of_inv w2.inv fun _ h => h.elim)) fun s3 ⟨F, _⟩ => ?_
  have hsame3 : SameOutside s2.data.dmem s3.data.dmem fun a =>
      InRange (rspOf m0 - 128#64 - BitVec.ofNat 64 Sa) (Sa + 8) a ∨ InRange q (64 * h.cap.toNat) a := F.same
  have w3 : Way rt S σ m0 (Gd m0) (Bd h) σ1 s3.data.dmem := w2.write hsame3 F.kept fun p hp => by
    rcases hp with hp | hp
    · obtain ⟨k1, k2, -, k4, k5⟩ := stack_ok I (low (by omega) hp)
      exact ⟨w2.free k1 k2 k4, k5, w2.some k1 k2 k4, .inr (.inl (low_stack I hS (by omega) hp))⟩
    · obtain ⟨j, hj, rfl⟩ := qi _ hp
      exact ⟨w2.live.1 _ hlq j hj, hcopy.got _ (.inl hp), b1 j hj,
        (N.from_ j hj).1.imp_right fun hx => .inr (.inr (.inr hx))⟩
  have hr3 : rspOf s3.data = rspOf m0 - 128#64 := F.rsp
  have hdi3 : reg s3.data .rdi = h.ptr := F.rdi
  obtain ⟨c1, c2, c3, -⟩ := w3.live.2.2 _ hlo1
  have low3 : ∀ p, scratchRet s3.data Sa p → scratchRet m0 S p := fun p hp =>
    low (n := Sa + 8) (by omega) (by unfold scratchRet at hp; rwa [hr3] at hp)
  have run := hfree σ1 (64 * h.cap.toNat) s3.data ⟨⟨w3.pre I hS hr3, .inr ⟨by rw [hdi3]; exact hlo1,
    by rw [hdi3]; exact c1, by rw [hdi3]; exact c2, fun i hi hx => by
      rw [hdi3] at hx
      exact (stack_ok I (low3 _ hx)).2.2.2.1 (hB _ (inRange_self hi))⟩⟩, (by call_rule F.mid.df)⟩
  rw [← show s3 = ⟨s3.data, Kraken.label! "free"⟩ by rw [← F.pc]] at run
  refine run.bind fun s4 ⟨hpc4, hsp4, ⟨σ2, hcase, hhk⟩, hdf4⟩ => ?_
  rw [hdi3] at hcase
  rcases hcase with ⟨hz, -⟩ | ⟨-, hp, hl2⟩
  · exact absurd hz a3
  have w4 : Way rt S σ m0 (Gd m0) (Bd h) σ2 s4.data.dmem := w3.call hp
    (fun p hx => low_stack I hS (n := Sa) (by omega) (by unfold scratch at hx; rwa [hr3] at hx))
    (fun p hx => .inr (hB p hx)) hB
    (fun p hx => (hp.2.2.2.2.1 p hx).imp_right fun hx => hx.elim .inr fun hx => .inl (hB p hx)) hhk
  -- what `free` leaves
  have keep4 : ∀ p, (s3.data.dmem.get? p).isSome → ¬ σ1.own p → ¬ scratch s3.data Sa p →
      ¬ InRange h.ptr (64 * h.cap.toNat) p → s4.data.dmem.get? p = s3.data.dmem.get? p := fun p k1 k2 k3 k4 =>
    hp.2.2.2.1 p fun hx => hx.elim k2 fun hx => hx.elim k3 fun hx => hx.elim k4 (not_none_of_some k1)
  have hM4 : Mid (resCall m0 h) k nc 64#64 q s4.data := F.mid.move hp.1.1 hdf4 fun o h32 ho => by
    obtain ⟨k1, k2, -, k4, -⟩ := stack_ok I (frame_stack I hS ho)
    refine keep4 _ (w3.some k1 k2 k4) (w3.free k1 k2 k4) (fun hx => ?_) fun hx => k4 (hB _ hx)
    unfold scratch at hx
    rw [hr3, NativeRustcX64.Sym.inRange_iff (by rw [hbe]; omega), hbe,
      toNat_add_ofNat _ _ (by show (rspOf m0 - 128#64).toNat + _ < _; rw [hb]; omega)] at hx
    have : (resCall m0 h).base.toNat = (rspOf m0).toNat - 128 := hb
    omega
  refine Eventually.monoR (ReservePcsSeg.finish_old (C := Conf.all) (x := resCall m0 h) hk hkf
    (hpc4.trans F.ret) (by rw [hsp4, hr3]; rfl) hM4 (w4.room I hS) (acc_all (res_al I))) fun s5 R =>
    post_of_done I hS w4 ?_ N.from_ N.align (fun i hi => ?_) n1 n2 n3 n4 R
  · rw [hl2, N.live, hblk, List.erase_cons_tail]
    · rfl
    · simp only [beq_iff_eq]
      intro e
      have e1 := congrArg Prod.fst e
      simp only at e1
      unfold Apart at hd
      rw [e1] at hd
      omega
  · have hi' : i < 64 * h.cap.toNat := by simpa [NativeRustcX64.bytesOf] using hi
    have hin : i < 64 * nc.toNat := by omega
    have e3 := F.bytes i (by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
      exact hi')
    have hbig : ¬ InRange h.ptr (64 * h.cap.toNat) (q + BitVec.ofNat 64 i) := fun hx =>
      not_both_of_apart hd b2 a2 (inRange_self hin) hx
    rw [keep4 _ (by rw [e3]; rfl) (w3.live.1 _ hlq i hin)
      (fun hx => (N.from_ i hin).2 (low3 _ (scratch_ret hx))) hbig, e3]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [show (resCall m0 h).ptr = h.ptr from rfl, hold _ (hB _ (inRange_self hi'))]

/-- **`do_reserve_and_handle` of `pcs` on `Vec<Line>`**, with the stops `Stp`: those of a refused `posix_memalign`
(`ClaimNull (growCalls kf)`), and each stop if the layout can overflow, for more than `2 ^ 56` lines. -/
theorem reserve_linesTo {Stp : MachineState → Prop} {k kf most : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Sa) (hcpy : MemcpySpec rt Sa) (hfree : FreeSpec rt Sa) (hS : Sa + 128 ≤ S)
    (hover : 2 ^ 57 ≤ 2 * most + 4 → ∀ st, AtStop st → Stp st) (hnull : ∀ st, ClaimNull (growCalls kf) st → Stp st)
    (hmost : most < 2 ^ 64) : ReserveLinesTo Stp rt S most := by
  intro σ h m0 ⟨I, hask, hhas⟩
  have hsum : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hask hmost
  have h01 := I.2.1.1.2.1
  have hcap : h.cap.toNat < 2 ^ 57 := by
    by_cases hc : 0 < h.cap.toNat
    · have := (I.2.1.2.2.1.2.2 _ (I.2.2.2.2.1 (h.ptr, 64 * h.cap.toNat)
        (by rw [show h.block lineBytes = _ from block_pos (c := h.cap) (q := h.ptr) hc]
            exact List.mem_singleton_self _)).1).2.2.2.1
      have : 64 * h.cap.toNat < 2 ^ 61 := this
      omega
    · omega
  obtain ⟨hrcx, hr8⟩ := I.2.2.2.2.2.1 rfl
  have hw0 : Way rt S σ m0 (Gd m0) (Bd h) σ m0.dmem := .start I.2.1
  have hR := hw0.room I hS
  have e128 : rspOf m0 - 128#64 + 128#64 = rspOf m0 := BitVec.sub_add_cancel _ _
  have hs : Start (resCall m0 h) (reg m0 .rsi) (reg m0 .rdx) m0 := by
    refine ⟨e128.symm, rfl, rfl, rfl, BitVec.eq_of_toNat_eq hrcx, BitVec.eq_of_toNat_eq hr8, fun _ _ => rfl, I.1.df, ?_,
      ?_, ?_⟩
    · have := W8.of_wordAt I.2.2.1.1
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · have := W8.of_wordAt I.2.2.1.2
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · show W8 m0.dmem (rspOf m0 - 128#64 + 128#64) _
      rw [e128]
      exact W8.of_ret fun i hi => (stack_ok I (by
        have := frame_stack I hS (o := 128 + i) (by omega)
        rwa [← ProverAsm.Runtime.add_ofNat_add, show (BitVec.ofNat 64 128) = 128#64 from rfl, e128] at this)).1
  rw [show Kraken.label! pcsReserveSym = Host.addrOf (k + 0) from hk.label (by decide +kernel)]
  refine Eventually.bindR (ReservePcsSeg.to_memalign (C := Conf.all) (x := resCall m0 h)
    (st := ⟨m0, Host.addrOf (k + 0)⟩) hk hkf rfl hs hsum (Nat.lt_trans hcap (by decide)) hR (acc_all (res_al I))) fun s1 h1 => ?_
  rcases h1 with ⟨h1, hbig⟩ | ⟨nc, n1, n2, n3, n4, -, h1⟩
  · -- the layout's overflow
    refine .done _ (.inr (hover ?_ _ h1.atStop))
    have hbig : 2 ^ 57 ≤ X64.Reserve.newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat 64 := hbig
    unfold X64.Reserve.newCap at hbig
    simp only [show ¬ (64 : Nat) = 1 by decide, ite_false] at hbig
    omega
  have mid : ∀ {v s2}, Mid (resCall m0 h) k nc 64#64 v s1.data → Got rt S σ h m0 (64 * nc.toNat) s1.data s2 →
      Mid (resCall m0 h) k nc 64#64 v s2 := fun M G => M.move G.regs G.df fun o h1 h2 => G.high o (by omega) h2
  rcases h1 with ⟨hc, A⟩ | ⟨hc, A, hcw⟩
  · -- the old capacity 0
    have hc : h.cap = 0#64 := hc
    refine (memalign_call I hpm hS (by omega) A).bind fun s2 ⟨hpc, hsp, G⟩ => ?_
    obtain ⟨σ1, w2, hr⟩ := G.res
    rcases hr with ⟨hax, href⟩ | ⟨hax, q, htmp, N⟩
    · exact Eventually.monoR (ReservePcsSeg.null_new (C := Conf.all) (x := resCall m0 h) hk hkf hpc
        hsp (mid A.mid G) hax (w2.room I hS) (acc_all (res_al I)) href) fun _ h => .inr (hnull _ h)
    have hq0 := (w2.live.2.2 (q, 64 * nc.toNat) (by rw [N.live]; exact List.mem_cons_self)).2.2.1
    have hblk : h.block lineBytes = [] := ite_eq_left hc
    refine Eventually.monoR (ReservePcsSeg.finish_new (C := Conf.all) (x := resCall m0 h) hk hkf hpc
      hsp (mid A.mid G) htmp hax hq0 (w2.room I hS) (acc_all (res_al I))) fun s3 R =>
      .inl (post_of_done I hS w2 (by rw [hblk]; exact N.live) N.from_ N.align (fun i hi => ?_) n1 n2 n3 n4 R)
    simp [NativeRustcX64.bytesOf, hc] at hi
  · -- a block to copy and to free
    have hc0 : 0 < h.cap.toNat := Nat.pos_of_ne_zero fun e => hc (BitVec.eq_of_toNat_eq e)
    refine (memalign_call I hpm hS (by omega) A).bind fun s2 ⟨hpc, hsp, G⟩ => ?_
    obtain ⟨σ1, w2, hr⟩ := G.res
    have hcap2 : W8 s2.data.dmem (rspOf m0 - 128#64 + 24#64) h.cap := hcw.move fun i hi => by
      show s2.data.dmem.get? (rspOf m0 - 128#64 + 24#64 + BitVec.ofNat 64 i) = _
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
      have := G.high (24 + i) (by omega) (by omega)
      rw [← ProverAsm.Runtime.add_ofNat_add] at this
      exact this
    rcases hr with ⟨hax, href⟩ | ⟨hax, q, htmp, N⟩
    · exact Eventually.monoR (ReservePcsSeg.null_old (C := Conf.all) (x := resCall m0 h) hk hkf hpc
        hsp (mid A.mid G) hcap2 hax (w2.room I hS) (acc_all (res_al I)) href) fun _ h => .inr (hnull _ h)
    exact (regrow_call hk hkf I hcpy hfree hS hpc hsp (mid A.mid G) hcap2 hc0 w2 G.old hax htmp N n1 n2 n3 n4).mono
      fun _ => .inl

/-- **`ReserveLinesSpec`**, from the same contracts. -/
theorem reserve_lines {k kf : Nat} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Sa) (hcpy : MemcpySpec rt Sa) (hfree : FreeSpec rt Sa) (hS : Sa + 128 ≤ S) :
    ReserveLinesSpec rt S := fun σ h m hm =>
  reserve_linesTo (most := 2 ^ 64 - 1) hk hkf hpm hcpy hfree hS (fun _ _ h => h)
    (fun _ h => (h.alloc (ReservePcsSeg.growCalls_exits (kf := kf))).atStop) (by decide) σ h m
    ⟨hm.1, Nat.le_pred_of_lt hm.2, Nat.le_pred_of_lt h.cap.isLt⟩

end

end

#guard_axioms reserve_linesTo
#guard_axioms reserve_lines

end ProverX64V3Clmul.Ntt.Transpose.ReserveCall
