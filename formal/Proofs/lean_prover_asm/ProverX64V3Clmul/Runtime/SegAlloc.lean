module

public import ProverX64V3Clmul.Runtime.SegQuiet
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A claim's segments that end at the allocator

`SegQuiet` serves a segment whose code wrote only the claim's stack, and whose call keeps the live blocks. Here the
code may have written any byte of the claim's footprint (`jWr`: its rows, its stack, its worker's `SCRATCH` cell, the
blocks in its worker's hands), and the call may be `posix_memalign` or `free`. All of it holds for any job.

- `RtCuts.posix_cut`: the ghost clauses of a `posix_memalign` that gave a block, as `RtCuts.malloc_cut` is `malloc`'s.
- `foot_facts`: each byte of the footprint is data memory, none of the runtime's, in no GOT slot and no worker's number.
- `SegCall`, `SegCall.of`: the claim's code is at a call, and since the segment's start it wrote only its footprint.
- `SegCall.here`, `SegCall.posixIn`, `SegCall.free`: a segment with no call, `AlignedIn` at `posix_memalign`, and
`FreeIn`, given the next boundary at each return.
- `post_keep`: a byte that a call leaves as it was.
-/

namespace ProverAsm.Runtime.RtCuts

open NativeRustcX64

public section

/-- **`posix_memalign`** that gave the block `(q, n)` and wrote its address at `out`, which the claim may write. The
block is `w`'s. -/
theorem posix_cut [Kraken.Labels] {rt : Runtime} {T S w : Nat} {γ : Ghost} {σ' : RtState} {d : DataMem}
    {m m' : MachineData} {X : BitVec 64 → Prop} {out q : BitVec 64} {n : Nat} (hg : GhostOk rt T γ d)
    (hk : Kept d m.dmem) (hs : SameOutside d m.dmem X) (hX : ∀ p, scratch m S p ∨ InRange out 8 p → X p)
    (ho : Mapped m.dmem out 8) (ho' : Mapped m'.dmem out 8) (h : RtPost rt S γ.rt σ' (InRange out 8) m m')
    (hng : NoGift γ.rt σ' m) (hH : Handed S γ.rt σ' (fun _ ↦ False) m m' q n) (hlive : σ'.live = (q, n) :: γ.rt.live) :
    CutOk rt T w γ (handOut γ w (q, n) σ') d m'.dmem X (fun _ ↦ False) := by
  obtain ⟨⟨-, hk'⟩, hinv, hla, hso, -, hgot, hth⟩ := h
  -- the memory at the call, with the out word as the call leaves it
  let d2 : DataMem := writeBytes m.dmem out (fun i ↦ (m'.dmem.get? (out + BitVec.ofNat 64 i)).getD 0) 8
  have hin : ∀ p, InRange out 8 p → d2.get? p = m'.dmem.get? p := fun p hp ↦ by
    show (writeBytes _ _ _ 8).get? p = _
    rw [get?_writeBytes _ _ _ _ _ (by decide), ite_eq_left (show (p - out).toNat < 8 from hp), BarFix.at_off]
    have back : ∀ x : Option UInt8, x.isSome → some (x.getD 0) = x := fun x hx ↦ by cases x <;> simp_all
    exact back _ (BarFix.mapped ho' hp)
  have hout : ∀ p, ¬ InRange out 8 p → d2.get? p = m.dmem.get? p := fun p hp ↦ by
    show (writeBytes _ _ _ 8).get? p = _
    rw [get?_writeBytes _ _ _ _ _ (by decide)]
    exact ite_eq_right hp
  have hk2 : Kept m.dmem d2 := kept_writeBytes _ _ _ _
  have none2 : ∀ p, (m.dmem.get? p).isNone → (d2.get? p).isNone := fun p hp ↦ by
    rw [hout p fun h ↦ not_isSome hp (BarFix.mapped ho h)]
    exact hp
  refine malloc_core (S := S) (m := { m with dmem := d2 }) hg (fun p hp ↦ hk2 p (hk p hp)) (fun p hp ↦ ?_)
    (fun p hp ↦ hX p (.inl hp)) (fun p hp hm ↦ ?_) ⟨hinv, hla, hgot⟩ (fun p hp ↦ ?_)
    (fun p hp ↦ (hng p hp).imp_right fun h ↦ .inl (none2 p h)) hth hlive fun p hp ↦ ?_
  · exact (hout p fun h ↦ hp (hX p (.inr h))).trans (hs p hp)
  · by_cases hi : InRange out 8 p
    · exact BarFix.mapped ho' hi
    · have hm : (d2.get? p).isSome := hm
      rw [hout p hi] at hm
      exact hk' p (fun h ↦ h.elim hp False.elim) hm
  · by_cases hi : InRange out 8 p
    · exact (hin p hi).symm
    · refine (hso p ?_).trans (hout p hi).symm
      rintro (h | h | h | h)
      · exact hp (.inl h)
      · exact hp (.inr (.inl h))
      · exact hi h
      · exact hp (.inr (.inr (.inr (none2 p h))))
  · exact (handed_src hH hp).imp_right (Or.imp_left (none2 p))

end

end ProverAsm.Runtime.RtCuts

namespace ProverX64V3Clmul.Runtime.SegAlloc

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- **What the footprint's bytes need of the job** `D`, for claim `c`, with the ghost state `γ`: the claim's own rows as
`LocalJob.bytes` and `fixed` give them, the cells off the GOT slots, and the blocks in the worker's hands in memory that
the runtime could hand out. -/
structure FootOk [Kraken.Labels] (D : Disp) (W : Claim → BitVec 64 → Prop) (c : Claim) (γ : Ghost) : Prop where
  rows : ∀ q, W c q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ GotApart q 1
  cells : CellsGot D.T D.tbs D.off
  hands : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q

/-- **A claim entered at `m0` is at a call**, in the state `m`, with `S` bytes of stack for the callee. The segment
started with the memory `d` and the ghost state `γ`, and it wrote only the claim's footprint since. -/
structure SegCall [Kraken.Labels] (D : Disp) (U : Prop) (W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData)
    (γ : Ghost) (d : DataMem) (S : Nat) (m : MachineData) : Prop where
  ghost : GhostOk D.rt D.T γ d
  kept : Kept d m.dmem
  same : SameOutside d m.dmem fun q => jWr D U W c m0 γ q ∧ ¬ D.Id q
  pre : RtPre D.rt S γ.rt m
  sub : ∀ q, scratchRet m S q → scratchRet m0 D.S q
  foot : ∀ q, jWr D U W c m0 γ q → ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1
  df : m.df = false

end

public section

/-- A byte of a region apart from the GOT slots is in no GOT slot. -/
theorem gotApart_byte [Kraken.Labels] {a q : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) :
    GotApart q 1 := fun l hl i hi hin => by
  refine h l hl i hi ?_
  rw [BarFix.one hin]
  exact hq

/-- **A byte that a call leaves as it was**: data memory at the call, none of the runtime's, not on the callee's stack,
and not among the bytes `G` that the call takes or writes. -/
theorem post_keep [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G Rel : BitVec 64 → Prop}
    {m m' : MachineData} (hp : RtPostRel rt S σ σ' G Rel m m') {q : BitVec 64} (hm : (m.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ scratch m S q) (hG : ¬ G q) : m'.dmem.get? q = m.dmem.get? q :=
  hp.2.2.2.1 q fun h => h.elim ho fun h => h.elim hs fun h => h.elim hG fun h => not_isSome h hm

section
variable [Host] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
  {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} {c : Claim} {m0 : MachineData}
  {γ : Ghost} {S i : Nat}

/-- **Each byte of the footprint** is no worker's number, data memory, none of the runtime's and in no GOT slot. -/
theorem foot_facts (O : LocalJob.EntryOk D) (hF : FootOk D W c γ) (hco : ClaimOf D.T D.job.tasks c)
    (hstk : rspOf m0 = D.stk c.worker) {d : DataMem} (hg : GhostOk D.rt D.T γ d) (hpl : Solid D γ d) {q : BitVec 64}
    (hq : jWr D U W c m0 γ q) : ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 := by
  have hid : D.Id q → D.Local q := fun h => .inr (.inl h)
  rcases LocalJob.jWr_cases hq with h | h | ⟨-, h⟩ | h
  · obtain ⟨h1, h2, h3, h4⟩ := hF.rows q h
    obtain ⟨p1, p2, -⟩ := hpl q h2 h3
    exact ⟨fun h => h1 (hid h), p1, p2, h4⟩
  · have hl := LocalJob.scratch_local hstk hco h
    obtain ⟨p1, p2, -⟩ := hpl q (O.loc q hl).2 fun h' => O.loc_src hl (src_iff.2 h')
    exact ⟨fun hi => O.cell q hi (.inl ⟨_, hco.2.2, LocalJob.scratch_stk hstk h⟩), p1, p2, (O.loc q hl).1.2.1⟩
  · obtain ⟨p1, p2, -⟩ := hpl q (O.cell_mapped hco.2.2 h) fun h' => O.cell_src hco.2.2 h (src_iff.2 h')
    exact ⟨fun hi => O.cell_loc hco.2.2 h (hid hi), p1, p2, gotApart_byte (hF.cells c.worker hco.2.2).1 h⟩
  · have hr := hF.hands q h
    obtain ⟨b, hb, h⟩ := h
    have hl := hg.2.1 _ hco.2.2 b hb
    refine ⟨fun hi => O.loc_src (hid hi) (src_iff.2 hr), BarFix.mapped (hg.1.2.1.2.2 b hl).1 h, fun ho => ?_,
      gotApart_byte (hg.1.2.2.2.1 b hl) h⟩
    rw [← BarFix.at_off b.1 q] at ho
    exact hg.1.2.1.1 b hl _ h ho

/-- **A claim at a call**, from what `LocalJob.walk` gives: its code wrote only its footprint, and the callee's stack,
entered `j` bytes below the claim's entry, is in the claim's. -/
theorem SegCall.of (O : LocalJob.EntryOk D) (hF : FootOk D W c γ) (hco : ClaimOf D.T D.job.tasks c)
    (hstk : rspOf m0 = D.stk c.worker) (h0 : StackOk m0 D.S) {d : DataMem} (hg : GhostOk D.rt D.T γ d)
    (hpl : Solid D γ d) {m : MachineData} (hk : Kept d m.dmem) (hs : SameOutside d m.dmem (jWr D U W c m0 γ))
    (hdf : m.df = false) {j : Nat} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : S + j ≤ D.S) :
    SegCall D U W c m0 γ d S m := by
  have hf : ∀ q, jWr D U W c m0 γ q → ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
    fun q hq => foot_facts O hF hco hstk hg hpl hq
  have sub : ∀ q, scratchRet m S q → scratchRet m0 D.S q := fun q h => scratchRet_down h0 hr hj h
  have fs : ∀ q, scratchRet m S q → ¬ D.Id q ∧ (d.get? q).isSome ∧ ¬ γ.rt.own q ∧ GotApart q 1 :=
    fun q h => hf q (.inr (.inl (sub q h)))
  have hg' : GhostOk D.rt D.T γ m.dmem :=
    LocalJob.ghostOk_congr hg (fun q hq => hs q fun h => (hf q h).2.2.1 hq) hk
      fun l hl i hi => hs _ fun h => (hf _ h).2.2.2 l hl i hi (BarFix.self _)
  obtain ⟨h1, h2, -⟩ := h0
  have e1 : (rspOf m).toNat = (rspOf m0).toNat - j := by
    rw [hr]
    exact ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  refine ⟨hg, hk, fun q hq => hs q fun h => hq ⟨h, (hf q h).1⟩, ⟨⟨by omega, by omega, fun i hi => hk _ (fs _ ?_).2.1⟩,
    hg'.1.1, hg'.1.2.1, fun p hp => (fs p hp).2.2.1, hg'.1.2.2,
    fun l hl i hi hp => (fs _ hp).2.2.2 l hl i hi (BarFix.self _)⟩, sub, hf, hdf⟩
  exact ProverAsm.Runtime.inRange_ofNat hi (by omega)

/-- The hole across the segment's own writes, then a call that leaves it alone. -/
theorem SegCall.hole {d : DataMem} {m m' : MachineData} (h : SegCall D U W c m0 γ d S m) (hh : HoleKept m m')
    (p : BitVec 64) (hin : InHole p) (hn : (d.get? p).isNone) : (m'.dmem.get? p).isNone := by
  refine hh p hin ?_
  rw [h.same p fun hq => not_isSome hn (h.foot p hq.1).2.1]
  exact hn

/-- **A segment that ends without a call**, the live blocks and the runtime's state as they were. -/
theorem SegCall.here {st st1 : MachineState} (h : SegCall D U W c m0 γ st.data.dmem S st1.data) (hU : U) (hA : ¬ A)
    (hi : i + 1 ≠ n c) (hB : B c m0 (i + 1) (γ.tok c.worker) st1) :
    SegPost D U A W Q n B c m0 i γ st (fun _ => False) st1 := by
  obtain ⟨-, g2, g3, g4⟩ := h.ghost
  have hc : RtCuts.CutOk D.rt D.T c.worker γ γ st.data.dmem st1.data.dmem
      (fun q => jWr D U W c m0 γ q ∧ ¬ D.Id q) fun _ => False :=
    ⟨⟨⟨h.pre.2.1, h.pre.2.2.1, h.pre.2.2.2.2.1⟩, g2, g3, g4⟩,
      ⟨fun q _ hq => h.kept q hq, fun _ _ => rfl, fun _ hb => .inl hb, fun _ hq => .inl hq,
        fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩,
      fun _ hq => hq.elim, fun _ hq => .inl hq, fun _ hb hb' => hb'.resolve_left fun h => h hb,
      fun q hq => h.same q fun h => hq (.inl h)⟩
  exact hc.segPost (fun _ hq => hq) hB (fun hn => absurd hU hn) (fun ha => absurd ha hA)
    (h.hole (HoleKept.refl st1.data)) hi

/-- **A segment that ends at `posix_memalign`**: `AlignedIn`, given the next boundary at each return. The out word is in
the claim's footprint. A call that gives a block puts it in the worker's hands. -/
theorem SegCall.posixIn {st st1 : MachineState} (h : SegCall D U W c m0 γ st.data.dmem S st1.data) (hU : U) (hA : ¬ A)
    (hi : i + 1 ≠ n c) (hS : D.rt.budget ≤ S) (hcr : CallRule st1.data) (hpc : st1.pc = Kraken.label! "posix_memalign")
    {j N : Nat} (hj : 3 ≤ j) (hal : (reg st1.data .rsi).toNat = 2 ^ j) (hN : (reg st1.data .rdx).toNat = N)
    (hsz : 0 < (reg st1.data .rdx).toNat)
    (hnw : NoWrap (reg st1.data .rdi) 8) (hout : ∀ q, InRange (reg st1.data .rdi) 8 q → jWr D U W c m0 γ q)
    (hoff : ∀ q, InRange (reg st1.data .rdi) 8 q → ¬ scratchRet st1.data S q)
    (hok : ∀ (σ' : RtState) (q : BitVec 64) (st' : MachineState),
      RtPost D.rt S γ.rt σ' (InRange (reg st1.data .rdi) 8) st1.data st'.data →
      σ'.live = (q, (reg st1.data .rdx).toNat) :: γ.rt.live → (reg st'.data .rax).setWidth 32 = 0 →
      WordAt st'.data.dmem (reg st1.data .rdi) 8 q.toNat →
      Handed S γ.rt σ' (fun _ => False) st1.data st'.data q (reg st1.data .rdx).toNat →
      q.toNat % (reg st1.data .rsi).toNat = 0 → st'.pc = retOf st1.data →
      rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false →
      B c m0 (i + 1) ((q, (reg st1.data .rdx).toNat) :: γ.tok c.worker) st')
    (hfail : ∀ (σ' : RtState) (st' : MachineState), RtPost D.rt S γ.rt σ' (fun _ => False) st1.data st'.data →
      σ'.live = γ.rt.live → (reg st'.data .rax).setWidth 32 ≠ 0 → st'.pc = retOf st1.data →
      rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false → B c m0 (i + 1) (γ.tok c.worker) st') :
    AlignedIn (D.rt.at γ.rt) j N (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st1
      (SegPost D U A W Q n B c m0 i γ st fun _ => False) := by
  have hbyte : ∀ i < 8, InRange (reg st1.data .rdi) 8 (reg st1.data .rdi + BitVec.ofNat 64 i) :=
    fun i hi => ProverAsm.Runtime.inRange_ofLt hi
  have hmap : Mapped st1.data.dmem (reg st1.data .rdi) 8 := fun i hi =>
    h.kept _ (h.foot _ (hout _ (hbyte i hi))).2.1
  have hXs : ∀ p, scratch st1.data S p → jWr D U W c m0 γ p ∧ ¬ D.Id p := fun p hp =>
    have hj : jWr D U W c m0 γ p := .inr (.inl (h.sub p (BarFix.toRet hp)))
    ⟨hj, (h.foot p hj).1⟩
  refine ⟨hal, hN, S, γ.rt, ⟨hS, rfl⟩, hpc,
    ⟨h.pre, ⟨j, hj, hal⟩, hmap, hnw, fun i hi => ⟨?_, hoff _ (hbyte i hi)⟩, ?_, hsz⟩,
    hcr, fun q hq => ⟨.inr (.inr (.inr (.inl (h.sub q hq)))), .inr (.inl (h.sub q hq))⟩, hout, ?_⟩
  · exact (h.foot _ (hout _ (hbyte i hi))).2.2.1
  · intro l hl i hi hin
    exact (h.foot _ (hout _ hin)).2.2.2 l hl i hi (BarFix.self _)
  · rintro st' ⟨h1, h2, ⟨σ', hc, hh⟩, hdf⟩
    rcases hc with ⟨hx, q, hp, hng, hw, hH, hmod, hl⟩ | ⟨hx, hp, hl⟩
    · have cut := RtCuts.posix_cut (w := c.worker) h.ghost h.kept h.same
        (fun p hp => hp.elim (hXs p) fun hp => ⟨hout p hp, (h.foot p (hout p hp)).1⟩) hmap hw.1 hp hng hH hl
      refine cut.segPost (fun _ hq => hq) ?_ (fun hn => absurd hU hn) (fun ha => absurd ha hA) (h.hole hh) hi
      have e : (RtCuts.handOut γ c.worker (q, (reg st1.data .rdx).toNat) σ').tok c.worker =
          (q, (reg st1.data .rdx).toNat) :: γ.tok c.worker := ite_eq_left rfl
      rw [e]
      exact hok σ' q st' hp hl hx hw hH hmod h1 h2 hdf
    · have hB := hfail σ' st' hp hl hx h1 h2 hdf
      obtain ⟨⟨-, hk'⟩, hinv, hla, hso, hown, hgot, hth⟩ := hp
      have cut := RtCuts.quiet_core (w := c.worker) h.ghost h.kept h.same hXs
        (fun q ho => hk' q fun h => h.elim ho False.elim) ⟨hinv, hla, hgot⟩ hso hown hth hl
      exact cut.segPost (fun _ hq => hq) hB (fun hn => absurd hU hn) (fun ha => absurd ha hA) (h.hole hh) hi

/-- The same as `RtCallIn`. -/
theorem SegCall.posix {st st1 : MachineState} (h : SegCall D U W c m0 γ st.data.dmem S st1.data) (hU : U) (hA : ¬ A)
    (hi : i + 1 ≠ n c) (hS : D.rt.budget ≤ S) (hcr : CallRule st1.data) (hpc : st1.pc = Kraken.label! "posix_memalign")
    (hal : ∃ k, 3 ≤ k ∧ (reg st1.data .rsi).toNat = 2 ^ k) (hsz : 0 < (reg st1.data .rdx).toNat)
    (hnw : NoWrap (reg st1.data .rdi) 8) (hout : ∀ q, InRange (reg st1.data .rdi) 8 q → jWr D U W c m0 γ q)
    (hoff : ∀ q, InRange (reg st1.data .rdi) 8 q → ¬ scratchRet st1.data S q)
    (hok : ∀ (σ' : RtState) (q : BitVec 64) (st' : MachineState),
      RtPost D.rt S γ.rt σ' (InRange (reg st1.data .rdi) 8) st1.data st'.data →
      σ'.live = (q, (reg st1.data .rdx).toNat) :: γ.rt.live → (reg st'.data .rax).setWidth 32 = 0 →
      WordAt st'.data.dmem (reg st1.data .rdi) 8 q.toNat →
      Handed S γ.rt σ' (fun _ => False) st1.data st'.data q (reg st1.data .rdx).toNat →
      q.toNat % (reg st1.data .rsi).toNat = 0 → st'.pc = retOf st1.data →
      rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false →
      B c m0 (i + 1) ((q, (reg st1.data .rdx).toNat) :: γ.tok c.worker) st')
    (hfail : ∀ (σ' : RtState) (st' : MachineState), RtPost D.rt S γ.rt σ' (fun _ => False) st1.data st'.data →
      σ'.live = γ.rt.live → (reg st'.data .rax).setWidth 32 ≠ 0 → st'.pc = retOf st1.data →
      rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false → B c m0 (i + 1) (γ.tok c.worker) st') :
    RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) D.stop st1
      (SegPost D U A W Q n B c m0 i γ st fun _ => False) :=
  have ⟨_, hk, he⟩ := hal
  (h.posixIn hU hA hi hS hcr hpc hk he rfl hsz hnw hout hoff hok hfail).call

/-- **A segment that ends at `free`** of a block in the worker's hands: `FreeIn`, given the next boundary at each
return. The other blocks stay in the worker's hands. -/
theorem SegCall.free (O : LocalJob.EntryOk D) (hF : FootOk D W c γ) (hco : ClaimOf D.T D.job.tasks c)
    (hstk : rspOf m0 = D.stk c.worker) {st st1 : MachineState}
    (h : SegCall D U W c m0 γ st.data.dmem S st1.data) (hU : U) (hA : ¬ A) (hi : i + 1 ≠ n c) (hS : D.rt.budget ≤ S) (hcr : CallRule st1.data)
    (hpc : st1.pc = Kraken.label! "free") {N : Nat} (hb : (reg st1.data .rdi, N) ∈ γ.tok c.worker)
    (hB : ∀ (σ' : RtState) (st' : MachineState),
      RtPostRel D.rt S γ.rt σ' (InRange (reg st1.data .rdi) N) (InRange (reg st1.data .rdi) N) st1.data st'.data →
      σ'.live = γ.rt.live.erase (reg st1.data .rdi, N) → st'.pc = retOf st1.data →
      rspOf st'.data = rspOf st1.data + 8#64 → st'.data.df = false →
      B c m0 (i + 1) ((γ.tok c.worker).filter fun b => decide (b ≠ (reg st1.data .rdi, N))) st') :
    FreeIn (D.rt.at γ.rt) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st1 (SegPost D U A W Q n B c m0 i γ st) := by
  have hl := h.ghost.2.1 _ hco.2.2 _ hb
  obtain ⟨hmap, hnw, hne, -⟩ := h.pre.2.2.1.2.2 _ hl
  have hblk : ∀ q, InRange (reg st1.data .rdi) N q → jWr D U W c m0 γ q := fun q hq =>
    .inr (.inr (.inr ⟨_, hb, .inl hU, hq⟩))
  have hRW : ∀ q, scratchRet st1.data S q ∨ InRange (reg st1.data .rdi) N q → jWr D U W c m0 γ q := fun q hq =>
    hq.elim (fun hq => .inr (.inl (h.sub q hq))) (hblk q)
  refine ⟨S, γ.rt, N, ⟨hS, rfl⟩, hpc, ⟨h.pre, .inr ⟨hl, hmap, hnw, fun i hi hs => ?_⟩⟩, hcr,
    fun q hq => ⟨.inr (.inr (hRW q (hq.imp_right And.right))), hRW q (hq.imp_right And.right)⟩, ?_⟩
  · -- the block is memory that the runtime could hand out, the stack is not
    exact O.loc_src (LocalJob.scratch_local hstk hco (h.sub _ hs))
      (src_iff.2 (hF.hands _ ⟨_, hb, ProverAsm.Runtime.inRange_ofLt hi⟩))
  · rintro st' ⟨h1, h2, ⟨σ', hc, hh⟩, hdf⟩
    obtain ⟨-, hp, hl'⟩ := hc.resolve_left fun h' => hne h'.1
    obtain ⟨σ2, cut⟩ := RtCuts.free_cut (S := S) hco.2.2 h.ghost h.kept h.same
      (fun q hq => ⟨hRW q (hq.imp_left BarFix.toRet), (h.foot q (hRW q (hq.imp_left BarFix.toRet))).1⟩) hb
      ⟨σ', hc, hh⟩ hne
    refine cut.segPost (fun _ hq => hq) ?_ (fun hn => absurd hU hn) (fun ha => absurd ha hA) (h.hole hh) hi
    have e : (RtCuts.swapOut γ c.worker (reg st1.data .rdi, N) [] σ2).tok c.worker =
        (γ.tok c.worker).filter fun b => decide (b ≠ (reg st1.data .rdi, N)) := by
      exact (ite_eq_left rfl).trans (List.nil_append _)
    rw [e]
    exact hB σ' st' hp hl' h1 h2 hdf

end

end

#guard_axioms ProverAsm.Runtime.RtCuts.posix_cut
#guard_axioms SegCall.of
#guard_axioms SegCall.posix
#guard_axioms SegCall.free

end ProverX64V3Clmul.Runtime.SegAlloc
