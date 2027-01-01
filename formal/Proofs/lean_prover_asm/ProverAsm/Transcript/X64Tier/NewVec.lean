module

public import ProverAsm.Transcript.X64Tier.Common
public import ProverX64V3Clmul.Runtime.Common
public import NativeProver.Transcript.Bytes
public import Elf.X64.Sym.Cfg.RtKeep
public import Elf.X64.Sym.Cfg.RtPost
public import Bridge.ProverAsm.Statement.TranscriptTier.SampleVec
import ProverAsm.Runtime.Hole
import Mathlib.Tactic.Ring

/-!
# A function that fills a new `Vec` with what it draws from the transcript

The facts on memory of a function with the transcript at RSI and its result, a `Vec`'s 24 bytes, at RDI: a frame of `F`
bytes, one `malloc` of `B` bytes, then writes in the frame, at the result, in the sponge's state and in the block.

- `Base`: the call's precondition, and its parts as numbers (`Nums`).
- `Mal`: what `malloc` did and memory since (`W`). `Mal.bnums`: the block is apart from what the precondition names.
- `newVec_post`: the postcondition's part on the runtime, the transcript and the hole.
-/

namespace ProverAsm.Transcript.X64Tier.NewVec

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym hiding inRange_iff
open NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Runtime (inRange_iff)

/-! ## The function's memory -/

@[expose] public section

/-- The function's frame of `F` bytes below the entry's RSP. -/
abbrev Frame (F : Nat) (m0 : MachineData) : BitVec 64 → Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 F) F

/-- The callees' stack: the `N - F` bytes below the frame. -/
abbrev Below (F N : Nat) (m0 : MachineData) : BitVec 64 → Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 N) (N - F)

/-- The outer memory: the runtime's, and the callees' stack. -/
def Out (F N : Nat) (σ : RtState) (m0 : MachineData) (a : BitVec 64) : Prop := σ.own a ∨ Below F N m0 a

/-- What the function writes after `malloc`'s return: the frame, the callees' stack, `out`, the
transcript's state, the block of `B` bytes. -/
def W (F B N : Nat) (m0 : MachineData) (buf : BitVec 64) (a : BitVec 64) : Prop :=
  Frame F m0 a ∨ Below F N m0 a ∨ InRange (reg m0 .rdi) 24 a ∨ InRange (reg m0 .rsi) stateSize a ∨
    InRange buf B a

/-- The base of `malloc`'s GOT slot, ghost 18. -/
def Labs [Kraken.Labels] (g : Nat → BitVec 64) : Prop := g 18 = gotAddr "malloc"

/-- What `malloc` did, called from `m1` with RSP the frame's base, returning `buf` in `m2`, and
memory since at `d` (`W`). -/
def Mal [Kraken.Labels] (F B : Nat) (rt : Runtime) (Sm N : Nat) (σ : RtState) (m0 : MachineData)
    (buf : BitVec 64) (d : MachineData) : Prop :=
  0 < B ∧ B < 2 ^ 63 ∧
    ∃ (m1 m2 : MachineData) (σ' : RtState),
      reg m1 .rdi = BitVec.ofNat 64 B ∧
      rspOf m1 = rspOf m0 - BitVec.ofNat 64 F ∧ SameOutside m0.dmem m1.dmem (Frame F m0) ∧
      KeptRel (rtRel σ.own) m0.dmem m1.dmem ∧
      Allocated rt Sm σ σ' m1 m2 buf B (MallocAligned B) Host.refuses ∧
      Kept m2.dmem d.dmem ∧ SameOutside m2.dmem d.dmem (W F B N m0 buf) ∧ d.df = false

/-- A range the precondition gives: data memory at the entry, not wrapping, not the runtime's. -/
def Solid (σ : RtState) (m0 : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ NoWrap a n ∧ ∀ i < n, (m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧
    ¬ σ.own (a + BitVec.ofNat 64 i)

end

public section

variable [Kraken.Labels] {rt : Runtime} {F B Sm N : Nat} {σ : RtState} {m0 : MachineData}

/-- **Memory since `malloc` after a step** that keeps mapped memory and the direction flag and
writes only in `W`. -/
theorem Mal.step {buf : BitVec 64} {d d' : MachineData} (h : Mal F B rt Sm N σ m0 buf d)
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) {V : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem V) (hV : ∀ a, V a → W F B N m0 buf a) :
    Mal F B rt Sm N σ m0 buf d' := by
  obtain ⟨h1, h2, m1, m2, σ', h3, h4, h5, h6, h7, hk2, hs2, hdf2⟩ := h
  exact ⟨h1, h2, m1, m2, σ', h3, h4, h5, h6, h7, hk2.trans hk,
    (hs2.trans hs).mono fun a h ↦ h.elim id (hV a), hdf.trans hdf2⟩

/-- After `malloc`, the direction flag is clear. -/
theorem Mal.df {buf : BitVec 64} {d : MachineData} (hmal : Mal F B rt Sm N σ m0 buf d) :
    d.df = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hmal
  exact h

omit [Kraken.Labels] in
/-- **A byte mapped at `malloc`'s call and not the runtime's is no byte of the block.** -/
theorem handed_ne {S : Nat} {σ σ' : RtState} {m1 m2 : MachineData} {buf : BitVec 64} {n : Nat}
    (hh : Handed S σ σ' (fun _ ↦ False) m1 m2 buf n) {q : BitVec 64}
    (hmap : (m1.dmem.get? q).isSome) (hown : ¬ σ.own q) {i : Nat} (hi : i < n) :
    buf + BitVec.ofNat 64 i ≠ q := by
  rintro rfl
  rcases (hh.2.2 i hi).1 with h | h | h
  · exact hown h
  · rw [Option.isNone_iff_eq_none] at h
    rw [h] at hmap
    exact absurd hmap (by decide)
  · exact h

omit [Kraken.Labels] in
/-- Ranges that share no byte and do not wrap are apart. -/
theorem apart_of_ne {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (ha : NoWrap a n)
    (h : ∀ i < n, ∀ j < n', a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b n' := by
  unfold NoWrap at ha
  unfold Apart
  have := b.isLt
  by_contra hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · apply h (b.toNat - a.toNat) (by omega) 0 (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 (by omega) (a.toNat - b.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- What `malloc` handed out: the block, live, not wrapping, data memory at `d`, its bytes the
runtime's or not data memory at the entry. -/
theorem Mal.handed {buf : BitVec 64} {d : MachineData} (hmal : Mal F B rt Sm N σ m0 buf d)
    (hne : buf ≠ 0) :
    NoWrap buf B ∧ Mapped d.dmem buf B ∧
      ∀ i < B, σ.own (buf + BitVec.ofNat 64 i) ∨
        m0.dmem.get? (buf + BitVec.ofNat 64 i) = none := by
  obtain ⟨-, -, m1, m2, σ', -, -, -, hk01, ⟨-, hc, -⟩, hk2, -, -⟩ := hmal
  rcases hc with ⟨h0, -⟩ | ⟨-, hh, -, -⟩
  · exact absurd h0 hne
  refine ⟨hh.2.1, hh.1.of_kept hk2, fun i hi ↦ ?_⟩
  rcases (hh.2.2 i hi).1 with h | h | h
  · exact .inl h
  · rcases hk01.isNoneRt h with ho | hn
    · exact .inl ho
    · exact .inr (Option.isNone_iff_eq_none.mp hn)
  · exact h.elim

/-- **The block is apart from every solid range.** -/
theorem buf_apart {buf : BitVec 64} {d : MachineData} (hmal : Mal F B rt Sm N σ m0 buf d)
    (hne : buf ≠ 0) {a : BitVec 64} {n : Nat} (hs : Solid σ m0 a n) :
    Apart buf B a n := by
  have hn := hmal.1
  obtain ⟨hnw, -, hb⟩ := hmal.handed hne
  refine apart_of_ne (by omega) hs.1 hnw fun i hi j hj he ↦ ?_
  rcases hb i hi with h | h
  · rw [he] at h
    exact (hs.2.2 j hj).2 h
  · have := (hs.2.2 j hj).1
    rw [← he, h] at this
    exact absurd this (by decide)

omit [Kraken.Labels] in
/-- `malloc`'s scratch stack, below the frame, is on the callees' stack. -/
theorem scratch_below {m1 : MachineData} (hr1 : rspOf m1 = rspOf m0 - BitVec.ofNat 64 F)
    (hSm : Sm + F ≤ N) (hN : N ≤ (rspOf m0).toNat) {a : BitVec 64}
    (h : scratch m1 Sm a) : Below F N m0 a := by
  unfold scratch InRange at h
  unfold Below InRange
  rw [hr1] at h
  obtain ⟨k, rfl⟩ : ∃ k, N = F + Sm + k := ⟨N - F - Sm, by omega⟩
  have e : a - (rspOf m0 - BitVec.ofNat 64 (F + Sm + k)) =
      a - (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 Sm) + BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    ring
  have := (rspOf m0).isLt
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A byte outside what the function writes keeps its value** since the entry: not the
runtime's, data memory at the entry, not on the callees' stack nor in `W`. -/
theorem Mal.same {buf : BitVec 64} {d : MachineData} (hmal : Mal F B rt Sm N σ m0 buf d)
    (hSm : Sm + F ≤ N) (hN : N ≤ (rspOf m0).toNat) {a : BitVec 64}
    (hown : ¬ σ.own a) (hmap : (m0.dmem.get? a).isSome) (hW : ¬ W F B N m0 buf a) :
    d.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨-, -, m1, m2, σ', -, hr1, hso1, hk1, ⟨hpost, -⟩, -, hso2, -⟩ := hmal
  have hF : ¬ Frame F m0 a := fun h ↦ hW (.inl h)
  rw [hso2 _ hW, hpost.2.2.2.1 _ fun h ↦ ?_, hso1 _ hF]
  rcases h with h | h | h | h
  · exact hown h
  · exact hW (.inr (.inl (scratch_below hr1 hSm hN h)))
  · exact h
  · rcases hk1.isNoneRt h with ho | hn
    · exact (hown ho).elim
    · rw [Option.isNone_iff_eq_none] at hn
      rw [hn] at hmap
      exact absurd hmap (by decide)

end

/-! ## The precondition -/

@[expose] public section

/-- **The call's precondition**, with `N` bytes of stack: the transcript at RSI (`sp`, `pf`, `os`, its heap `ph`), the
result's 24 bytes at RDI, and what every call site has (RSP `8` modulo `16`, both objects off the GOT slots). -/
structure Base [Kraken.Labels] (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8)
    (os : List (List UInt8)) (ph : PsHeap) (m0 : MachineData) : Prop where
  rtPre : RtPre rt N σ m0
  df : m0.df = false
  ps : ProverStateAt σ m0.dmem (reg m0 .rsi) sp pf os ph
  rc : RcAt m0.dmem
  disj : Disjoint (stackRegion m0 N :: (reg m0 .rdi, 24) :: (rcAddr, rcSize) ::
    (reg m0 .rsi, psSize) :: ph.blocks)
  own : NotOwned σ [(reg m0 .rdi, 24), (reg m0 .rsi, psSize), (rcAddr, rcSize)]
  rsp16 : (rspOf m0).toNat % 16 = 8
  gotOut : GotApart (reg m0 .rdi) 24
  outMap : Mapped m0.dmem (reg m0 .rdi) 24
  gotPs : GotApart (reg m0 .rsi) psSize

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {F B N : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-! ## Ranges of the precondition -/

theorem Base.stackOk (h : Base rt N σ sp pf os ph m0) : StackOk m0 N := h.rtPre.1

/-- The stack's base as a number. -/
theorem Base.stack_toNat (h : Base rt N σ sp pf os ph m0) :
    (rspOf m0 - BitVec.ofNat 64 N).toNat = (rspOf m0).toNat - N := by
  have := (h.stackOk).1
  have := (rspOf m0).isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem Base.nw (h : Base rt N σ sp pf os ph m0) {r : Region}
    (hr : r ∈ stackRegion m0 N :: (reg m0 .rdi, 24) :: (rcAddr, rcSize) :: (reg m0 .rsi, psSize) ::
      ph.blocks) : NoWrap r.1 r.2 := (h.disj).1 r hr

/-- The pairwise apartness of the precondition's regions, by index. -/
theorem Base.apart (h : Base rt N σ sp pf os ph m0) {i j : Nat} {a b : Region}
    (hij : i < j)
    (ha : (stackRegion m0 N :: (reg m0 .rdi, 24) :: (rcAddr, rcSize) :: (reg m0 .rsi, psSize) ::
      ph.blocks)[i]? = some a)
    (hb : (stackRegion m0 N :: (reg m0 .rdi, 24) :: (rcAddr, rcSize) :: (reg m0 .rsi, psSize) ::
      ph.blocks)[j]? = some b) : Apart a.1 a.2 b.1 b.2 := by
  have hp := (h.disj).2
  rw [List.pairwise_iff_getElem] at hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact hp i j hi hj hij

/-- The numbers of the precondition's ranges. -/
structure Nums (N : Nat) (m0 : MachineData) [Kraken.Labels] : Prop where
  r8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  hN : N ≤ (rspOf m0).toNat
  out : (reg m0 .rdi).toNat + 24 ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat
  ps : (reg m0 .rsi).toNat + 288 ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rsi).toNat
  rc : rcAddr.toNat + 192 ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ rcAddr.toNat
  outPs : (reg m0 .rdi).toNat + 24 ≤ (reg m0 .rsi).toNat ∨ (reg m0 .rsi).toNat + 288 ≤ (reg m0 .rdi).toNat
  outRc : (reg m0 .rdi).toNat + 24 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (reg m0 .rdi).toNat
  rcPs : rcAddr.toNat + 192 ≤ (reg m0 .rsi).toNat ∨ (reg m0 .rsi).toNat + 288 ≤ rcAddr.toNat
  outNw : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64
  psNw : (reg m0 .rsi).toNat + 288 ≤ 2 ^ 64
  rcNw : rcAddr.toNat + 192 ≤ 2 ^ 64

theorem Base.nums (h : Base rt N σ sp pf os ph m0) : Nums N m0 := by
  have hs := (h.stack_toNat)
  have hst := (h.stackOk)
  have a01 := h.apart (i := 0) (j := 1) (by decide) rfl rfl
  have a02 := h.apart (i := 0) (j := 2) (by decide) rfl rfl
  have a03 := h.apart (i := 0) (j := 3) (by decide) rfl rfl
  have a12 := h.apart (i := 1) (j := 2) (by decide) rfl rfl
  have a13 := h.apart (i := 1) (j := 3) (by decide) rfl rfl
  have a23 := h.apart (i := 2) (j := 3) (by decide) rfl rfl
  have n1 := h.nw (List.mem_cons_of_mem _ List.mem_cons_self)
  have n2 := h.nw (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have n3 := h.nw (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))
  simp only [stackRegion, Apart, NoWrap, psSize, rcSize] at a01 a02 a03 a12 a13 a23 n1 n2 n3
  rw [hs] at a01 a02 a03
  exact ⟨hst.2.1, hst.1, by omega, by omega, by omega, a13, a12, a23, n1, n3, n2⟩

/-- The precondition's ranges that the function writes are not the runtime's. -/
theorem Base.own_out (h : Base rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange (reg m0 .rdi) 24 p) : ¬ σ.own p :=
  h.own p ⟨_, List.mem_cons_self, hp⟩

theorem Base.own_ps (h : Base rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange (reg m0 .rsi) psSize p) : ¬ σ.own p :=
  h.own p ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hp⟩

theorem Base.own_rc (h : Base rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange rcAddr rcSize p) : ¬ σ.own p :=
  h.own p ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hp⟩

/-- The frame and the callees' stack are the call's scratch stack. -/
theorem Base.frame_scratch (h : Base rt N σ sp pf os ph m0) {a : BitVec 64} (hN : F ≤ N)
    (ha : Frame F m0 a ∨ Below F N m0 a) : scratch m0 N a := by
  have hs := h.stack_toNat
  have h1 := h.stackOk.1
  have h2 := (rspOf m0).isLt
  have hf : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold scratch
  rw [inRange_iff (by rw [hs]; omega), hs]
  unfold Frame Below at ha
  rw [inRange_iff (by rw [hf]; omega), inRange_iff (by rw [hs]; omega), hf, hs] at ha
  omega

/-- The call's scratch stack is mapped and not the runtime's. -/
theorem Base.scratch_solid (h : Base rt N σ sp pf os ph m0) {a : BitVec 64}
    (ha : scratch m0 N a) : (m0.dmem.get? a).isSome ∧ ¬ σ.own a := by
  have hst := (h.stackOk)
  have hs := (h.stack_toNat)
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
  refine ⟨hst.2.2 i (by omega), (h.rtPre).2.2.2.1 _ ?_⟩
  unfold scratchRet
  exact ProverAsm.Commit.X64.inRange_add _ (by omega)

/-- `out`'s and the state's bytes are mapped at the entry. -/
theorem Base.out_map (h : Base rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange (reg m0 .rdi) 24 p) : (m0.dmem.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
  exact h.outMap i hi

theorem Base.fs_map (h : Base rt N σ sp pf os ph m0) {p : BitVec 64}
    (hp : InRange (reg m0 .rsi) stateSize p) : (m0.dmem.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
  exact FsAt.mapped (h.ps).1 i hi

/-! ## The runtime's postcondition -/

omit [Kraken.Labels] in
/-- The call's scratch stack, with the return address. -/
theorem scratchRet_of {S : Nat} {a : BitVec 64} (h : scratch m0 S a) : scratchRet m0 S a :=
  InRange.mono h (by omega)

/-- **The runtime after `malloc` and the writes since**: its postcondition from the entry, the
call giving it `out` and the transcript, its memory only what it had or what was not data memory,
the block live. -/
theorem rtPost_alloc {Sm : Nat} (h : Base rt N σ sp pf os ph m0)
    (hSm : Sm + F ≤ N) {buf : BitVec 64} {d : MachineData}
    (hmal : Mal F B rt Sm N σ m0 buf d) (hne : buf ≠ 0) (hsv : SavedOff (fun p ↦ σ.own p ∨ False) m0 d) :
    ∃ σ', RtPost rt N σ σ'
        (fun p ↦ InRange (reg m0 .rdi) 24 p ∨ InRange (reg m0 .rsi) psSize p) m0 d ∧
      (∀ p, σ'.own p → σ.own p ∨ (m0.dmem.get? p).isNone) ∧
      σ'.live = (buf, B) :: σ.live := by
  have hN : F ≤ N := by omega
  have hnums := h.nums
  have hbuf := hmal.handed hne
  obtain ⟨-, -, m1, m2, σ', -, hr1, hso1, hk1, ⟨hpost, hc, -⟩, hk2, hso2, -⟩ := hmal
  rcases hc with ⟨h0, -⟩ | ⟨-, hh, -, hlive⟩
  · exact absurd h0 hne
  have hgs := hpost.got
  have hthr := hpost.threads
  obtain ⟨-, hinv, hla, hso12, hown12, -⟩ := hpost
  have hown' : ∀ p, σ'.own p → σ.own p ∨ (m0.dmem.get? p).isNone := fun p hp ↦ by
    rcases hown12 p hp with h1 | h1 | h1
    · exact .inl h1
    · rcases hk1.isNoneRt h1 with ho | hn
      · exact .inl ho
      · exact .inr hn
    · exact h1.elim
  have hno : ∀ p, (m0.dmem.get? p).isSome → ¬ σ.own p → ¬ σ'.own p := fun p hm ho ho' ↦ by
    rcases hown' p ho' with h1 | h1
    · exact ho h1
    · rw [Option.isNone_iff_eq_none] at h1
      rw [h1] at hm
      exact absurd hm (by decide)
  have hps : ∀ {p}, InRange (reg m0 .rsi) stateSize p → InRange (reg m0 .rsi) psSize p :=
    fun hp ↦ InRange.mono hp (by decide)
  -- The bytes written since `malloc`'s return are not the runtime's in `σ'`.
  have hWown : ∀ p, W F B N m0 buf p → ¬ σ'.own p := fun p hw ↦ by
    rcases hw with hw | hw | hw | hw | hw
    · exact hno p (h.scratch_solid (h.frame_scratch hN (.inl hw))).1
        (h.scratch_solid (h.frame_scratch hN (.inl hw))).2
    · exact hno p (h.scratch_solid (h.frame_scratch hN (.inr hw))).1
        (h.scratch_solid (h.frame_scratch hN (.inr hw))).2
    · exact hno p (h.out_map hw) (h.own_out hw)
    · exact hno p (h.fs_map hw) (h.own_ps (hps hw))
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hw
      exact (hh.2.2 i hi).2.1
  refine ⟨σ', ⟨hsv, rt.inv_frame σ' _ _ hinv fun p hp ↦ hso2 p fun hw ↦ hWown p hw hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk2, fun p hp ↦ ?_,
    fun p hp ↦ (hown' p hp).elim .inl fun h1 ↦ .inr (.inl h1),
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hso2 fun l hl i hi hw ↦ ?_, hthr⟩, hown', hlive⟩
  · -- Memory changed only where the runtime's postcondition allows.
    have hW : ¬ W F B N m0 buf p := fun hw ↦ hp (by
      rcases hw with hw | hw | hw | hw | hw
      · exact .inr (.inl (h.frame_scratch hN (.inl hw)))
      · exact .inr (.inl (h.frame_scratch hN (.inr hw)))
      · exact .inr (.inr (.inl (.inl hw)))
      · exact .inr (.inr (.inl (.inr (hps hw))))
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hw
        rcases hbuf.2.2 i hi with h1 | h1
        · exact .inl h1
        · exact .inr (.inr (.inr (by rw [h1]; rfl))))
    rw [hso2 p hW, hso12 p ?_, hso1 p fun hf ↦ hp (.inr (.inl (h.frame_scratch hN (.inl hf))))]
    rintro (h1 | h1 | h1 | h1)
    · exact hp (.inl h1)
    · exact hp (.inr (.inl (h.frame_scratch hN (.inr (scratch_below hr1 hSm hnums.hN h1)))))
    · exact h1
    · exact (hk1.isNoneRt h1).elim (fun ho => hp (.inl ho)) fun hn => hp (.inr (.inr (.inr hn)))
  · -- The GOT slots are off what the function writes.
    rcases hw with hw | hw | hw | hw | hw
    · exact (h.rtPre).2.2.2.2.2 l hl i hi (scratchRet_of (h.frame_scratch hN (.inl hw)))
    · exact (h.rtPre).2.2.2.2.2 l hl i hi (scratchRet_of (h.frame_scratch hN (.inr hw)))
    · exact h.gotOut l hl i hi hw
    · exact h.gotPs l hl i hi (hps hw)
    · exact hgs.2.1 _ (by rw [hlive]; exact List.mem_cons_self) l hl i hi hw

/-! ## The `ProverState` and the `Vec` -/

omit [Kraken.Labels] in
/-- The `ProverState`'s 288 bytes are data memory. -/
theorem ps_mapped {d : DataMem} {a : BitVec 64} {s : Sponge}
    (hps : ProverStateAt σ d a s pf os ph) : Mapped d a psSize := by
  obtain ⟨hfs, hpf, ho, -⟩ := hps
  have hv : ∀ (o : Nat) {hv : VecHdr} {len : Nat}, VecHdrAt d (a + BitVec.ofNat 64 o) hv len →
      ∀ j < 24, (d.get? (a + BitVec.ofNat 64 (o + j))).isSome := by
    intro o hv len hh j hj
    obtain ⟨h0, h8, h16, -⟩ := hh
    rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ 16 ≤ j) with hj' | hj' | hj'
    · have := h0.1 j hj'
      rwa [addr_add] at this
    · have := h8.1 (j - 8) (by omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add,
        show o + (8 + (j - 8)) = o + j by omega] at this
    · have := h16.1 (j - 16) (by omega)
      rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, addr_add,
        show o + (16 + (j - 16)) = o + j by omega] at this
  intro i hi
  simp only [psSize] at hi
  rcases (by omega : i < 240 ∨ (240 ≤ i ∧ i < 264) ∨ 264 ≤ i) with hi' | hi' | hi'
  · exact FsAt.mapped hfs i hi'
  · have := hv 240 hpf.1 (i - 240) (by omega)
    rwa [show 240 + (i - 240) = i by omega] at this
  · have := hv 264 ho (i - 264) (by omega)
    rwa [show 264 + (i - 264) = i by omega] at this

omit [Kraken.Labels] in
/-- The `ProverState`'s blocks: live, data memory, not wrapping. -/
theorem blocks_live {d : DataMem} {a : BitVec 64} {s : Sponge}
    (hps : ProverStateAt σ d a s pf os ph) :
    ∀ b ∈ ph.blocks, b ∈ σ.live ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 := by
  obtain ⟨-, hpf, -, hob, hlen, hsl, -⟩ := hps
  intro b hb
  simp only [PsHeap.blocks, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact hpf.2.1 b hb
  · exact hob b hb
  · obtain ⟨hv, hmem, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact (hsl i (by omega) hi).2.1 b hb

/-- **A solid range apart from the stack, `out` and the state is outside what the function
writes.** -/
theorem notW_of_solid {Sm : Nat} (h : Base rt N σ sp pf os ph m0) (hN : F ≤ N)
    {buf : BitVec 64} {d : MachineData} (hmal : Mal F B rt Sm N σ m0 buf d) (hne : buf ≠ 0)
    {a : BitVec 64} {n : Nat} (hs : Solid σ m0 a n)
    (hst : Apart a n (rspOf m0 - BitVec.ofNat 64 N) (N + 8)) (hout : Apart a n (reg m0 .rdi) 24)
    (hps : Apart a n (reg m0 .rsi) stateSize) {i : Nat} (hi : i < n) :
    ¬ W F B N m0 buf (a + BitVec.ofNat 64 i) := by
  have hnums := h.nums
  have hsnw : NoWrap (rspOf m0 - BitVec.ofNat 64 N) (N + 8) := by
    unfold NoWrap; rw [h.stack_toNat]; have := hnums.r8; have := hnums.hN; omega
  rintro (hw | hw | hw | hw | hw)
  · exact not_inRange_of_apart hst hs.2.1 hsnw hi
      (InRange.mono (h.frame_scratch hN (.inl hw)) (by omega))
  · exact not_inRange_of_apart hst hs.2.1 hsnw hi
      (InRange.mono (h.frame_scratch hN (.inr hw)) (by omega))
  · exact not_inRange_of_apart hout hs.2.1 (by unfold NoWrap; exact hnums.outNw) hi hw
  · exact not_inRange_of_apart hps hs.2.1 (by unfold NoWrap; have := hnums.psNw; simp only [stateSize]; omega) hi hw
  · exact not_inRange_of_apart (ProverAsm.Commit.X64.Apart.symm (buf_apart hmal hne hs)) hs.2.1
      (hmal.handed hne).1 hi hw

omit [Kraken.Labels] in
/-- A byte of a range apart from another is not one of the other's. -/
theorem apart_notIn {a b p : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hp : InRange a n p) : ¬ InRange b m p := by
  unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb]
  unfold Apart at h
  omega

/-- The precondition's regions after the stack, `out`'s, and after `out`, the state's. -/
theorem Base.disj_out (h : Base rt N σ sp pf os ph m0) :
    Disjoint ((reg m0 .rdi, 24) :: (rcAddr, rcSize) ::
      (reg m0 .rsi, psSize) :: ph.blocks) :=
  Disjoint.sublist (List.sublist_cons_self _ _) (h.disj)

theorem Base.disj_ps (h : Base rt N σ sp pf os ph m0) :
    Disjoint ((reg m0 .rsi, psSize) :: ph.blocks) :=
  Disjoint.sublist ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))
    (h.disj_out)

/-- The block apart from the precondition's regions: a byte of the stack, `out` or the state is
none of the `ProverState`'s blocks. -/
theorem Base.block_apart (h : Base rt N σ sp pf os ph m0) {b : Region} (hb : b ∈ ph.blocks) :
    Apart (rspOf m0 - BitVec.ofNat 64 N) (N + 8) b.1 b.2 ∧ Apart (reg m0 .rdi) 24 b.1 b.2 ∧
      Apart (reg m0 .rsi) psSize b.1 b.2 :=
  ⟨Disjoint.head_apart (h.disj) b (by simp [hb]),
    Disjoint.head_apart (h.disj_out) b (by simp [hb]),
    Disjoint.head_apart (h.disj_ps) b hb⟩

/-- **The `ProverState` at a return**: its sponge's state `s'`, the rest as at the entry, where
memory changed only in `R`, none of whose bytes is its last 48 or a block. -/
theorem ps_at {σ' : RtState} (h : Base rt N σ sp pf os ph m0) {d : MachineData} {s' : Sponge}
    (hfs : FsAt d.dmem (reg m0 .rsi) s') {R : BitVec 64 → Prop}
    (hs : SameOutside m0.dmem d.dmem R)
    (hR : ∀ q, R q → ¬ σ.own q ∧ (m0.dmem.get? q).isSome →
      ¬ InRange (reg m0 .rsi + BitVec.ofNat 64 proofOff) (psSize - proofOff) q ∧
        ¬ InRegions ph.blocks q)
    (hl : ∀ b ∈ σ.live, b ∈ σ'.live) :
    ProverStateAt σ' d.dmem (reg m0 .rsi) s' pf os ph := by
  have hbl := blocks_live (h.ps)
  refine ProverStateAt.keep_fs_rt (h.ps) hfs hs (fun q hq ↦ ?_) fun b hb ↦ hl b (hbl b hb).1
  have hps : InRange (reg m0 .rsi + BitVec.ofNat 64 proofOff) (psSize - proofOff) q →
      ¬ σ.own q ∧ (m0.dmem.get? q).isSome := fun hin ↦ by
    have hnw := (h.nums).psNw
    have hin' := InRange.of_off (m := psSize) hin (by decide) (by unfold NoWrap; exact hnw)
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin'
    exact ⟨h.own_ps hin', ps_mapped (h.ps) i hi⟩
  have hblk : InRegions ph.blocks q → ¬ σ.own q ∧ (m0.dmem.get? q).isSome := fun ⟨b, hb, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    exact ⟨(h.rtPre).2.2.1.1 b (hbl b hb).1 i hi, (hbl b hb).2.1 i hi⟩
  by_cases hc : ¬ σ.own q ∧ (m0.dmem.get? q).isSome
  · exact hR q hq hc
  · exact ⟨fun hin ↦ hc (hps hin), fun hin ↦ hc (hblk hin)⟩


/-- **`sample_vec` leaves the hole alone** after `malloc`: what it writes was data memory. -/
theorem Mal.holeKept {Sm : Nat} (h : Base rt N σ sp pf os ph m0) (hN : F ≤ N)
    {buf : BitVec 64} {d : MachineData} (hmal : Mal F B rt Sm N σ m0 buf d) (hne : buf ≠ 0) :
    HoleKept m0 d := by
  obtain ⟨-, -, m1, m2, σ', -, -, hso1, hk1, ⟨hpost, hc, hhole⟩, -, hso2, -⟩ := hmal
  have hbm : Mapped m2.dmem buf B := by
    rcases hc with ⟨h0, -⟩ | ⟨-, hh, -, -⟩
    · exact absurd h0 hne
    · exact hh.1
  have hk12 := hpost.keep
  refine ((HoleKept.of_sameOutside hso1 fun p hp ↦
    (h.scratch_solid (h.frame_scratch hN (.inl hp))).1).trans hhole).trans
    (HoleKept.of_sameOutside hso2 fun p hp ↦ ?_)
  rcases hp with hp | hp | hp | hp | hp
  · have s := h.scratch_solid (h.frame_scratch hN (.inl hp))
    exact hk12.getRt s.2 (hk1.getRt s.2 s.1)
  · have s := h.scratch_solid (h.frame_scratch hN (.inr hp))
    exact hk12.getRt s.2 (hk1.getRt s.2 s.1)
  · have hno := h.own _ ⟨_, List.mem_cons_self, hp⟩
    exact hk12.getRt hno (hk1.getRt hno (h.out_map hp))
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
    have hno := h.own_ps (ProverAsm.Commit.X64.inRange_add _ (n := psSize) (Nat.lt_of_lt_of_le hi (by decide)))
    exact hk12.getRt hno (hk1.getRt hno (h.fs_map hp))
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
    exact hbm i hi



/-! ## Numbers -/

/-- The frame's base as a number. -/
theorem Base.frame_toNat (h : Base rt N σ sp pf os ph m0) (hN : F ≤ N) :
    (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F := by
  have := (h.nums).hN
  have := (rspOf m0).isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte at `a + i`, `i < n`, of a range numerically apart from the stack is not on the
callees' stack. -/
theorem Base.not_below (h : Base rt N σ sp pf os ph m0) {a : BitVec 64} {n : Nat}
    (hap : a.toNat + n ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ a.toNat)
    (hnw : a.toNat + n ≤ 2 ^ 64) {i : Nat} (hi : i < n) :
    ¬ Below F N m0 (a + BitVec.ofNat 64 i) := by
  have hnums := h.nums
  have hs := h.stack_toNat
  have := hnums.hN
  have := hnums.r8
  unfold Below
  rw [inRange_iff (by rw [hs]; have := hnums.r8; omega), hs, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The transcript's state is off the frame. -/
theorem Base.ps_not_frame (h : Base rt N σ sp pf os ph m0) (hN : F ≤ N) {i : Nat}
    (hi : i < stateSize) : ¬ Frame F m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  have hnums := h.nums
  have hf := h.frame_toNat hN
  have := hnums.hN
  have := hnums.r8
  have := hnums.ps
  have := hnums.psNw
  unfold Frame
  simp only [stateSize] at *
  rw [inRange_iff (by rw [hf]; omega), hf, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The block's numbers: in range, apart from the stack, `out`, the transcript, the round
constants and `malloc`'s GOT slot. -/
structure BNums (N B : Nat) (m0 : MachineData) (buf : BitVec 64) [Kraken.Labels] : Prop where
  nw : buf.toNat + B ≤ 2 ^ 64
  st : buf.toNat + B ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ buf.toNat
  out : buf.toNat + B ≤ (reg m0 .rdi).toNat ∨ (reg m0 .rdi).toNat + 24 ≤ buf.toNat
  ps : buf.toNat + B ≤ (reg m0 .rsi).toNat ∨ (reg m0 .rsi).toNat + 288 ≤ buf.toNat
  got : buf.toNat + B ≤ (gotAddr "malloc").toNat ∨ (gotAddr "malloc").toNat + 8 ≤ buf.toNat

theorem Base.solid_stack (h : Base rt N σ sp pf os ph m0) :
    Solid σ m0 (rspOf m0 - BitVec.ofNat 64 N) (N + 8) := by
  have hst := h.stackOk
  have hs := h.stack_toNat
  refine ⟨by omega, by unfold NoWrap; rw [hs]; have := hst.1; have := hst.2.1; omega,
    fun i hi ↦ ⟨hst.2.2 i hi, (h.rtPre).2.2.2.1 _ ?_⟩⟩
  unfold scratchRet
  exact ProverAsm.Commit.X64.inRange_add _ hi

theorem Mal.bnums {Sm : Nat} {buf : BitVec 64} {d : MachineData} (h : Base rt N σ sp pf os ph m0)
    (hmal : Mal F B rt Sm N σ m0 buf d) (hne : buf ≠ 0) : BNums N B m0 buf := by
  have hnums := h.nums
  have hs := h.stack_toNat
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := (h.rtPre).2.2.2.2.1.1 "malloc" hm
  have a0 := buf_apart hmal hne (h.solid_stack)
  have a1 := buf_apart hmal hne (a := reg m0 .rdi) (n := 24)
    ⟨by decide, by unfold NoWrap; exact hnums.outNw, fun i hi ↦ ⟨h.outMap i hi,
      h.own_out (ProverAsm.Commit.X64.inRange_add _ hi)⟩⟩
  have a2 := buf_apart hmal hne (a := reg m0 .rsi) (n := 288)
    ⟨by decide, by unfold NoWrap; exact hnums.psNw, fun i hi ↦ ⟨ps_mapped (h.ps) i hi,
      h.own_ps (ProverAsm.Commit.X64.inRange_add _ hi)⟩⟩
  have a3 := buf_apart hmal hne (a := gotAddr "malloc") (n := 8)
    ⟨by decide, hgs.2.1, fun i hi ↦ ⟨hgs.1.1 i hi, hgs.2.2 i hi⟩⟩
  have hnw := (hmal.handed hne).1
  unfold Apart at a0 a1 a2 a3
  unfold NoWrap at hnw
  rw [hs] at a0
  exact ⟨hnw, by omega, a1, a2, a3⟩


/-! ## The postcondition -/

/-- **The return after `malloc`**: the runtime, the transcript with the sponge `s'`, the new live block and the hole. -/
theorem newVec_post {Sm : Nat} (h : Base rt N σ sp pf os ph m0) (hSm : Sm + F ≤ N) {buf : BitVec 64} {d : MachineData}
    (hmal : Mal F B rt Sm N σ m0 buf d) (hne : buf ≠ 0) (hsv : SavedOff (fun p ↦ σ.own p ∨ False) m0 d) {s' : Sponge}
    (hfs : FsAt d.dmem (reg m0 .rsi) s') :
    ∃ σ', RtPost rt N σ σ' (fun p ↦ InRange (reg m0 .rdi) 24 p ∨ InRange (reg m0 .rsi) psSize p) m0 d ∧
      NoGift σ σ' m0 ∧ σ'.live = (buf, B) :: σ.live ∧ ProverStateAt σ' d.dmem (reg m0 .rsi) s' pf os ph ∧
      (∀ q, InRange buf B q → σ.own q ∨ (m0.dmem.get? q).isNone) ∧ HoleKept m0 d := by
  have hN : F ≤ N := by omega
  have hnums := h.nums
  obtain ⟨hnw, -, hb⟩ := hmal.handed hne
  obtain ⟨σ', hrt, hown, hlive⟩ := rtPost_alloc h hSm hmal hne hsv
  refine ⟨σ', hrt, hown, hlive, ps_at h hfs
    (R := fun q ↦ σ.own q ∨ (m0.dmem.get? q).isNone ∨ W F B N m0 buf q) (fun q hq ↦ ?_) ?_
    (fun b hb ↦ by rw [hlive]; exact List.mem_cons_of_mem _ hb), fun q hq ↦ ?_, Mal.holeKept h hN hmal hne⟩
  · -- Memory changed only in the runtime's, where it was unmapped, or in `W`.
    refine Mal.same hmal hSm hnums.hN (fun ho ↦ hq (.inl ho)) ?_ (fun hw ↦ hq (.inr (.inr hw)))
    cases hm : m0.dmem.get? q with
    | none => exact (hq (.inr (.inl (by rw [hm]; rfl)))).elim
    | some _ => rfl
  · intro q hq ⟨ho, hm⟩
    rcases hq with hq | hq | hw
    · exact (ho hq).elim
    · rw [Option.isNone_iff_eq_none] at hq
      rw [hq] at hm
      exact absurd hm (by decide)
    · have hpsW : ∀ i < psSize - proofOff, ¬ W F B N m0 buf
          (reg m0 .rsi + BitVec.ofNat 64 proofOff + BitVec.ofNat 64 i) := by
        have hpn := hnums.psNw
        have t240 : (reg m0 .rsi + BitVec.ofNat 64 proofOff).toNat = (reg m0 .rsi).toNat + 240 :=
          toNat_add_ofNat _ _ (by simp only [proofOff]; omega)
        refine fun i hi ↦ notW_of_solid h hN hmal hne
          ⟨by decide, by unfold NoWrap; rw [t240]; simp only [psSize, proofOff]; omega,
            fun j hj ↦ ?_⟩ ?_ ?_ ?_ hi
        · rw [addr_add]
          have hj' : proofOff + j < psSize := by simp only [psSize, proofOff] at hj ⊢; omega
          exact ⟨ps_mapped (h.ps) _ hj', h.own_ps (ProverAsm.Commit.X64.inRange_add _ hj')⟩
        · unfold Apart; rw [t240, h.stack_toNat]; have := hnums.ps; have := hnums.hN; simp only [psSize,
          proofOff]; omega
        · unfold Apart; rw [t240]; have := hnums.outPs; simp only [psSize, proofOff]; omega
        · unfold Apart; rw [t240]; simp only [stateSize, psSize, proofOff]; omega
      refine ⟨fun hin ↦ ?_, fun ⟨b, hb, hin⟩ ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
        exact hpsW i hi hw
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
        have hbl := blocks_live (h.ps) b hb
        have hla := (h.rtPre).2.2.1
        obtain ⟨hs0, ho0, hp0⟩ := h.block_apart hb
        refine notW_of_solid h hN hmal hne
          ⟨((hla.2.2 b hbl.1).2.2.2.2).1, hbl.2.2, fun j hj ↦ ⟨hbl.2.1 j hj, hla.1 b hbl.1 j hj⟩⟩
          (ProverAsm.Commit.X64.Apart.symm hs0) (ProverAsm.Commit.X64.Apart.symm ho0) ?_ hi hw
        have := ProverAsm.Commit.X64.Apart.symm hp0
        unfold Apart at this ⊢
        simp only [psSize, stateSize] at *
        omega
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rcases hb i hi with h1 | h1
    · exact .inl h1
    · exact .inr (by rw [h1]; rfl)

end

end

end ProverAsm.Transcript.X64Tier.NewVec
