module

public import ProverAsm.Commit.X64.Keep.PubArrive
import ProverAsm.Heavy

/-!
# The segment of a sink call's first arrival: boundary `3`

Segment `2` of `pSegs` is the claimed block's nodes at the cut, their climb and the arrival at the unit's counter. This
module gives boundary `3`, right after the block's first `lock xadd`, and the segment from boundary `2` to it.

- `SinkAt3`: the facts of the memory now, and a snapshot. The facts now are the call's (`SinkCallAt`), the flags
  allocated, the representation of the model's state, and the claim's own place in it. The snapshot (`XaddBack`) is the
  machine's state for a memory `dc` of the past, the one right after the `lock xadd`. Only the call's stack is as in
  `dc`. Nothing says that a node, a counter or a flag now is as in `dc`, or as at an entry.
- A block that is the whole level of the cut has no `lock xadd`. Its state at boundary `3` is `absorb`'s epilogue after
  `complete` returned, in the second case of `XaddBack`. The claim's place is then `.done`.
- `sinkAt2_segN`: the field `seg` at boundary `2`, with its three ends. `Rd`, `Wr` and `L` are parameters. The sets hold
  the nodes of the block's climb alone.

The definition does not fix how many arrivals the claim has made. Only `loc` and `XaddBack` name its place.

Not here: the run from boundary `3`, and the final access sets.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Bus.X64.Coarsen (usize_known)
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The boundary -/

/-- **`absorb`'s epilogue after `complete` returned**, for the call entered at `m1` on the builder `b`. -/
abbrev AbsorbEnd [Host] (rt : Runtime) (Ss ka : Nat) (σ₀ : RtState) (m1 : MachineData) (b : Builder) (P : Place)
    (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K) : MachineState → Prop :=
  fun s ↦ ∃ g', AtF ka m1 Absorb.fsz σ₀ Ss (Xa m1 b P.np P.up P.ups fp) Absorb.cC
    (Absorb.PC rt Ss 4 σ₀ m1 (Xa m1 b P.np P.up P.ups fp) (Xn m1 b P.np P.up P.ups) b P.np P.up
      P.ups fp done first xs) g' s (rtRel σ₀.own)

/-- **The machine at boundary `3`, for a memory `dc` of the past**, with the claim's task at the place `pc`. `absorb`
was entered at `m1` with memory `d`, on a builder `b` of the context's shape, and memory was `dc`:

- right after a `lock xadd` of the call `C` of `complete`: its registers, its stack and its ghosts for the place `pc`
  (`XAt`), and what `absorb` needs of its return (`RetIn`);
- or at `absorb`'s epilogue, the task done.

The call's stack is as in `dc`. Nothing is said of the other bytes of the memory now. -/
def XaddBack [Host] (rt : Runtime) (Ss Sc S0 : Nat) (P : Place) (cx : Ctx)
    (ka kq w i : Nat) (m : MachineData) (pc : AbsorbPc) (st : MachineState) : Prop :=
  ∃ (d dc : DataMem) (σ₀ : RtState) (b : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool)
    (m1 : MachineData),
    (b.leaves = cx.lh ∧ b.cut = cx.sh.c ∧ b.numLeaves = 2 ^ cx.sh.h) ∧ Sink.Tail { m with dmem := d } m1 ∧
    reg m1 .rdi = P.hdr ∧
    AbsorbPreW rt Ss 4 σ₀ b P.np P.up P.ups fp done (callRow cx P w i) (callRows cx P w i) m1 ∧
    ((∃ (C : Complete.Call) (B : Builder) (sx : MachineState),
        XaddCall kq Sc S0 m1 b P.np P.up P.ups (callRow cx P w i) (callRows cx P w i)
          (AbsorbEnd rt Ss ka σ₀ m1 b P fp done (callRow cx P w i) (callRows cx P w i)) C sx ∧
        XAt kq C B pc ⟨{ st.data with dmem := dc }, st.pc⟩ ∧
        RetIn (AbsorbEnd rt Ss ka σ₀ m1 b P fp done (callRow cx P w i) (callRows cx P w i)) C
          (InBuilder P.np P.uptr (2 ^ P.N) P.cut) dc) ∨
      (pc = .done ∧ AbsorbEnd rt Ss ka σ₀ m1 b P fp done (callRow cx P w i) (callRows cx P w i)
        ⟨{ st.data with dmem := dc }, st.pc⟩)) ∧
    ∀ q, scratchRet m Ss q → st.data.dmem.get? q = dc.get? q

/-- **Boundary `3`**: the call for block `i` of claim `c`, entered with the data `m`, is right after its block's first
`lock xadd`, or at `absorb`'s epilogue, in the state `st`. The model is in the state `s`.

- `claim`, `lo`, `hi`: block `i` is the claim's.
- `call`: the machine's part of the precondition holds of the memory now, for the call's registers at the entry and some
  runtime state. It has the call's rows.
- `once`, `rep`: the flags are allocated, and the memory now represents `s`.
- `kept`, `ret`: each byte off `Fresh` that was data memory at the entry is data memory, and the return address is the
  entry's.
- `next`: the claim holds none of its later blocks.
- `loc`: the claim holds the block's task at a place, and the call's registers and stack are those of that place. -/
structure SinkAt3 [Host] (rt : Runtime) (Ss Sc S0 : Nat) (P : Place)
    (cx : Ctx) (a : BitVec 64) (ka kq w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop where
  claim : ClaimOf P.T (2 ^ (cx.sh.h - cx.sh.b - P.b)) c
  lo : c.start ≤ i
  hi : i < c.stop
  call : ∃ σ, SinkCallAt rt Ss P.sink P.readJ P.readHeap σ
      (callRow cx P w i) (callRows cx P w i) { m with dmem := st.data.dmem } ∧
    RtFresh (P.readJobP cx a) σ st.data.dmem
  once : OnceDone P.hdr st.data.dmem
  rep : P.readPRep cx w st.data.dmem s
  kept : KeptOff (P.readJobP cx a).Fresh m.dmem st.data.dmem
  ret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m)
  next : mBl (winTask cx P w) c (i + 1) (s.2 c)
  loc : ∃ pc, s.2 c (callRow cx P w i / 2 ^ cx.sh.b) = some pc ∧
    XaddBack rt Ss Sc S0 P cx ka kq w i m pc st

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc S0 : Nat} {P : Place} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-! ## Another claim's step -/

/-- **The machine's part of a call's precondition after another claim's step**, from the premises of the field `stable`.
The memory before is `M`, and the memory after is `M'`. -/
theorem sinkCall_stable {j : SinkJob} {first : Nat} {xs : List K} {m : MachineData} {M M' : DataMem} {σ : RtState}
    (hc : SinkCallAt rt Ss P.sink P.readJ P.readHeap σ first xs { m with dmem := M })
    (hk : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * xs.length) q → M'.get? q = M.get? q)
    (hrt : ∀ σ₀, RtAt rt σ₀ M → (∀ b ∈ P.readHeap M, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ P.readHeap M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * xs.length) q ∨
          JobByte P.readJ P.readHeap M q)) ∧
        RtFresh j σ₁ M' ∧
        ∀ b ∈ P.readHeap M', b ∈ P.readHeap M ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * xs.length) q)) :
    ∃ σ₁, SinkCallAt rt Ss P.sink P.readJ P.readHeap σ₁ first xs { m with dmem := M' } ∧
      RtFresh j σ₁ M' := by
  obtain ⟨⟨hst, hinv, hla, hso, hgs, -⟩, -, -, -, -, -, -, -, hJo, hHl, -, hrown, -⟩ := id hc
  have hown : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * xs.length) q ∨ P.readJ q → ¬ σ.own q :=
    fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact hso q hq
      · have h1 : ¬ σ.own (off (reg m .rdx) (q - reg m .rdx).toNat) := hrown _ hq
        unfold off at h1
        rwa [← ProverAsm.Runtime.eq_add_of_inRange hq] at h1
      · exact (hJo q hq).1
  obtain ⟨σ₁, hrt1, hl1, ho1, hf1, hb1⟩ := hrt σ ⟨hinv, hla, hgs⟩ hHl
  exact ⟨σ₁, sinkCallAt_change (m := { m with dmem := M }) hc
    (fun q hq ↦ by rw [hk q (Or.inl hq)]; exact mapped_of_scratchRet hst hq) (fun q hq ↦ hk q (Or.inr hq)) hrt1 hl1
    (fun q hq ho ↦ (ho1 q ho).elim (hown q hq) fun hn ↦ hn (hq.imp_right fun hq ↦ hq.imp_right Or.inl)) hb1, hf1⟩

/-! ## The segment -/

/-- **At `absorb`'s epilogue the frame holds the call's return address.** -/
theorem absorbEnd_ret {ka : Nat} {σ₀ : RtState} {m1 : MachineData} {b : Builder} {fp : Option (BitVec 64 × Nat)}
    {done : Nat → Bool} {first : Nat} {xs : List K} {s : MachineState}
    (h : AbsorbEnd rt Ss ka σ₀ m1 b P fp done first xs s) :
    word s.data.dmem (rspOf m1) = word m1.dmem (rspOf m1) := by
  obtain ⟨g, hA⟩ := h
  have hb0 : (Absorb.cC.envAt ka g s.data).regions[0]? = some (g 17, Absorb.fsz + 8) := rfl
  have hu := usize_known hA.m hA.m hb0 (off := Absorb.fsz) (v := .var 16) (by decide) (by decide) (fun _ _ ↦ rfl)
  rw [hA.fixed.base] at hu
  have e : word s.data.dmem (rspOf m1) = g 16 := by
    rw [ProverAsm.Bus.X64.word_of_usizeAt hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  exact e.trans hA.fixed.ret

/-- **A state after segment `2` is at boundary `3`.** The call was at boundary `2` in `st`, with the runtime at `σ₀`. In
`st₂` memory represents `s'`, the model's state after the segment. It is as in `st` off the call's stack, the nodes and
the counters, and each byte that is not the runtime's stays mapped. The claim holds the task at `pc`, and the machine is
at that place (`XaddBack`). Some memory that is as in `st₂` off the nodes and the counters has the entry's return
address. -/
theorem sinkAt3_of {ka kq : Nat} (h : P.Ok)
    (hcx : P.CtxOk cx 4) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss P cx a ka w c i m st s) {σ₀ : RtState}
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ₀ m st.data.dmem) {st₂ : MachineState} {s' : DataMem × (Claim → MLoc)}
    (hs' : s' = runSteps (((pSegs cx P.hdr P.np P.uptr (2 ^ P.N)
      P.cut P.Arena (fun _ ↦ a) (winTask cx P w) c i).getD 2 []).map
        (liftStep c)) s)
    (hrep : P.readPRep cx w st₂.data.dmem s')
    (hfr : ∀ q, ¬ scratchRet m Ss q →
      ¬ InBuilder P.np P.uptr (2 ^ P.N) P.cut q →
      st₂.data.dmem.get? q = st.data.dmem.get? q)
    (hk : KeptOff σ₀.own st.data.dmem st₂.data.dmem) {pc : AbsorbPc}
    (hloc : s'.2 c (callRow cx P w i / 2 ^ cx.sh.b) = some pc)
    (hback : XaddBack rt Ss Sc S0 P cx ka kq w i m pc st₂)
    (hret : ∃ d : DataMem, word d (rspOf m) = word (clearFlag P.hdr st.data.dmem
        (callRow cx P w i / 2 ^ cx.sh.b)) (rspOf m) ∧
      ∀ q, ¬ InBuilder P.np P.uptr (2 ^ P.N) P.cut q →
        d.get? q = st₂.data.dmem.get? q) :
    SinkAt3 rt Ss Sc S0 P cx a ka kq w c i m st₂ s' := by
  have hL := h.layout
  obtain ⟨s₁, h0, hs⟩ := h2.claimed
  obtain ⟨σ₂, hc, -⟩ := id h0.call
  obtain ⟨⟨hst, -, -, -, -, hgo⟩, -, -, -, -, -, -, hsJ, hJo, -, hoff, -, -, hrJ, -, -⟩ := id hc
  obtain ⟨⟨hinv, hla, hgs⟩, hlv, hfrsh, hno⟩ := id hsees
  have hBJ : ∀ q, InBuilder P.np P.uptr (2 ^ P.N) P.cut q →
      P.readJ q := fun q hq ↦ merkleJ_builder hq
  -- the block's flag: its byte is off the call's stack and its rows
  obtain ⟨d1, y, hRy, hy⟩ := h0.start h
  have ht := lt_of_atStartP hRy hy
  have hgD := samePRep_flags hL h2.rep h2.once
  have hAD := hgD.1.2 (callRow cx P w i / 2 ^ cx.sh.b) (by rw [hgD.2]; exact ht)
  have hsD := clearFlag_out (p := P.hdr) st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b)
  have hHD : P.readHeap (clearFlag P.hdr st.data.dmem
      (callRow cx P w i / 2 ^ cx.sh.b)) = P.readHeap st.data.dmem := readHeap_flag hL hAD hsD
  have hbD : (flagsPtr P.hdr st.data.dmem, flagsLen P.hdr st.data.dmem) ∈
      P.readHeap (clearFlag P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b)) := by
    rw [hHD]
    exact readHeap_sub _ _ (mem_merkleHeap h2.once)
  have hiD : InRange (flagsPtr P.hdr st.data.dmem) (flagsLen P.hdr st.data.dmem)
      (flagsPtr P.hdr st.data.dmem + BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b)) :=
    ProverAsm.Runtime.inRange_add (by rw [hgD.2]; exact ht)
  have hoffD : ¬ (scratchRet m Ss (flagsPtr P.hdr st.data.dmem +
        BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b)) ∨
      InRange (reg m .rdx) (8 * (callRows cx P w i).length) (flagsPtr P.hdr st.data.dmem +
        BitVec.ofNat 64 (callRow cx P w i / 2 ^ cx.sh.b))) :=
    sinkCallAt_off (m := { m with dmem := (clearFlag P.hdr st.data.dmem
      (callRow cx P w i / 2 ^ cx.sh.b)) }) (H := P.readHeap) hc hbD hiD
  have hDst : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx P w i).length) q →
      (clearFlag P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b)).get? q =
        st.data.dmem.get? q :=
    fun q hq ↦ hsD q fun h' ↦ hoffD (by rw [← eq_of_sub_lt_one h']; exact hq)
  -- the call's rows are off its stack, the nodes and the counters
  have hrs : ∀ q, InRange (reg m .rdx) (8 * (callRows cx P w i).length) q → ¬ scratchRet m Ss q :=
    fun q hq ↦ ProverAsm.Runtime.Fragment.not_scratchRet_of_offStack (m := { m with dmem := (clearFlag P.hdr
      st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b)) }) hst hoff hq
  have hrb : ∀ q, InRange (reg m .rdx) (8 * (callRows cx P w i).length) q → ¬ P.readJ q :=
    fun q hq ↦ by
      have h1 : ¬ P.readJ (off (reg m .rdx) (q - reg m .rdx).toNat) := hrJ _ hq
      unfold off at h1
      rwa [← ProverAsm.Runtime.eq_add_of_inRange hq] at h1
  -- the builder's header is as in `st`
  have hdr : ∀ k < mbBytes, st₂.data.dmem.get? (P.hdr + BitVec.ofNat 64 k) =
      st.data.dmem.get? (P.hdr + BitVec.ofNat 64 k) := fun k hk' ↦
    hfr _ (fun hq ↦ hsJ _ hq (readJ_header k hk')) (hL.hdr k hk').1
  have hH : P.readHeap st₂.data.dmem = P.readHeap st.data.dmem :=
    congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ P.regions.tail)
      (merkleHeap_hdr st.data.dmem st₂.data.dmem fun q ⟨k, hk', e⟩ ↦ by rw [e]; exact hdr k hk')
  -- the runtime's clauses at `σ₀`
  have hrt : RtAt rt σ₀ st₂.data.dmem := by
    refine ⟨rt.inv_frame σ₀ _ _ hinv fun q ho ↦ hfr q (fun hq ↦ hno q (Or.inl hq) ho) fun hq ↦
        hno q (Or.inr (Or.inr (Or.inl (hBJ q hq)))) ho,
      ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun k hk' ↦ hk _ (hla.1 b hb k hk') ((hla.2.2 b hb).1 k hk'), (hla.2.2 b hb).2⟩⟩,
      ProverAsm.Runtime.LibcWitness.GotSlots.frame hgs fun l hl k hk' ↦ hfr _ (hgo l hl k hk') fun hq ↦
        (hJo _ (hBJ _ hq)).2 l hl k hk' ?_⟩
    simp [InRange]
  have hc3 := sinkCallAt_change (M' := st₂.data.dmem) hc
    (fun q hq ↦ hk q (hno q (Or.inl hq)) (by rw [← hDst q (Or.inl hq)]; exact mapped_of_scratchRet hst hq))
    (fun q hq ↦ (hfr q (hrs q hq) fun hb ↦ hrb q hq (hBJ q hb)).trans (hDst q (Or.inr hq)).symm) hrt
    (fun b hb ↦ hlv b (by rwa [hH] at hb)) (fun q hq ↦ hno q (hq.imp_right fun hq ↦ hq.imp_right Or.inl))
    (fun b hb ↦ Or.inl (by
      show b ∈ P.readHeap (clearFlag P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b))
      rw [hHD, ← hH]
      exact hb))
  have hfr3 : RtFresh (P.readJobP cx a) σ₀ st₂.data.dmem := by
    intro q hq
    rcases hq with ho | hu | ⟨k, hk', -⟩
    · exact hfrsh q (Or.inl ho)
    · by_cases ho : σ₀.own q
      · exact hfrsh q (Or.inl ho)
      · refine hfrsh q (Or.inr (Or.inl ?_))
        cases hv : st.data.dmem.get? q with
        | none => rfl
        | some v =>
          have h1 := hk q ho (by rw [hv]; rfl)
          rw [Option.isNone_iff_eq_none.mp hu] at h1
          cases h1
    · exact absurd hk' (Nat.not_lt_zero k)
  have hword : word (clearFlag P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b)) (rspOf m) =
      word st.data.dmem (rspOf m) :=
    word_same fun _ hi ↦ hDst _ (Or.inl (scratchRet_ret (ProverAsm.Runtime.inRange_add hi)))
  refine
    { claim := h0.claim
      lo := h0.lo
      hi := h0.hi
      call := ⟨σ₀, hc3, hfr3⟩
      once := (hdr_words (cx := cx) (p := P.hdr) (Arena := P.Arena) hdr).1.mpr h2.once
      rep := hrep
      kept := fun q hq hm ↦ hk q (fun ho ↦ hq (hfrsh q (Or.inl ho))) (h2.kept q hq hm)
      ret := ?_
      next := fun t htt ↦ ?_
      loc := ⟨pc, hloc, hback⟩ }
  · obtain ⟨d, hd, hq⟩ := hret
    refine ((word_same (d := d) (d' := st₂.data.dmem) fun _ hi ↦ (hq _ fun hb ↦ ?_).symm).trans hd).trans
      (hword.trans h2.ret)
    exact hsJ _ (scratchRet_ret (ProverAsm.Runtime.inRange_add hi)) (hBJ _ hb)
  · -- the segment and the claim's step are steps of this block's task
    have hct := callRow_task h hcx w i
    have h1 : t ≠ winTask cx P w + i := by omega
    have h3 : t ≠ callRow cx P w i / 2 ^ cx.sh.b := by rw [hct]; exact h1
    rw [hs', pSegs_two_run]
    refine (runSteps_other c h1 3 s).trans ?_
    rw [hs]
    exact (liftStep_other c h3 s₁).trans (h0.bl t (by omega))

/-- **The field `seg` of `SinkCodeSteps`** at boundary `2`, for access sets that hold the segment's (`arriveRdN`,
`arriveWrN`) and words `L` that hold each counter that memory has (`hLc`). Its ends are a stop, the `lock xadd` with one
step after it into boundary `3`, and, for a block that is the whole level of the cut, boundary `3` itself.

The sets have any set `Nd` of the nodes' bytes that holds the nodes of the block's climb (`blockClimb`). -/
theorem sinkAt2_segN {Nd : BitVec 64 → Prop} {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : P.Ok) (hRI : P.Image) (hcx : P.CtxOk cx 4)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop}
    {L : DataMem → List (BitVec 64 × Nat)}
    (hLc : ∀ d j u, InUnits (2 ^ P.N) j u → (unitAddr P.uptr j u, 8) ∈ L d) {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss P cx a ka w c i m st s)
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ₀ m st.data.dmem) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hNd : ∀ q, blockClimb cx P (callRow cx P w i) q → Nd q)
    (hRd : ∀ q, arriveRdN Ss P (callRows cx P w i).length m Nd q → Rd q)
    (hWr : ∀ q, arriveWrN Ss m Nd q → Wr q) :
    let segs := pSegs cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
      P.Arena (fun _ ↦ a) (winTask cx P w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (fun st₁ ↦ Stp st₁ ∨
        (2 + 1 < segs.length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          _root_.step1 Host.exe st₁ (SinkAt3 rt Ss Sc S0 P cx a ka kq w c i m · s')) ∨
        SinkAt3 rt Ss Sc S0 P cx a ka kq w c i m st₁ s') st := by
  intro segs s'
  have hlen : 2 + 1 < segs.length := Nat.lt_of_lt_of_eq (show 2 + 1 < 67 by decide)
    (pSegs_length_eq cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
      P.Arena (fun _ ↦ a) (winTask cx P w) c i).symm
  obtain ⟨x, m1, hT, hp1, hsh, hA, hloc, hin, hrun⟩ := sinkAt2_arriveN (Stp := Stp) (pr := pr) hpa hpq h hRI hcx hfa hSs h2
    hsees hbl hleaf hSl hSc hb hHM hS0 hNd hRd hWr
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail hT).trans rfl
  -- the return address, from `absorb`'s epilogue
  have hrw : ∀ s2 : MachineState, AbsorbEnd rt Ss ka σ₀ m1 x.1 P (flagsHeld P (clearFlag P.hdr
        st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b))) (flagsDone P.hdr (clearFlag
        P.hdr st.data.dmem (callRow cx P w i / 2 ^ cx.sh.b))) (callRow cx P w i)
        (callRows cx P w i) s2 →
      word s2.data.dmem (rspOf m) = word (clearFlag P.hdr st.data.dmem
        (callRow cx P w i / 2 ^ cx.sh.b)) (rspOf m) := fun s2 hs2 ↦ by
    have h1 := absorbEnd_ret hs2
    rw [hrsp] at h1
    exact h1.trans (congrArg (fun d : DataMem ↦ word d (rspOf m)) hT.1)
  refine hrun.monoR fun st₁ hs1 ↦ ?_
  rcases hs1 with hs1 | ⟨C, hxC, hat, hstep⟩ | ⟨hr, hdn, h1, h3, h4⟩
  · exact Or.inl hs1
  · refine Or.inr (Or.inl ⟨hlen, ?_, step1_mono hstep fun st₂ ⟨q1, q2, q3, q4, q5⟩ ↦ ?_⟩)
    · obtain ⟨k, op, sz, e1, e2, e3, b, hb', e5⟩ := hat
      rw [List.mem_singleton] at hb'
      subst hb'
      exact ⟨k, op, sz, e1, e2, e3, _, hLc _ _ _ hin, e5⟩
    · obtain ⟨s2, hs2, he⟩ := q5.some hxC.pre.df.df
      exact sinkAt3_of h hcx h2 hsees rfl q2 q3 q4 hloc
        ⟨_, st₂.data.dmem, σ₀, x.1, _, _, m1, hsh, hT, hp1, hA, Or.inl ⟨C, _, st₁, hxC, q1, q5⟩, fun _ _ ↦ rfl⟩
        ⟨s2.data.dmem, hrw s2 hs2, he⟩
  · exact Or.inr (Or.inr (sinkAt3_of h hcx h2 hsees rfl h1 h3 h4 hloc
      ⟨_, st₁.data.dmem, σ₀, x.1, _, _, m1, hsh, hT, hp1, hA, Or.inr ⟨hdn, hr⟩, fun _ _ ↦ rfl⟩
      ⟨st₁.data.dmem, hrw st₁ hr, fun _ _ ↦ rfl⟩))

end

end

#guard_axioms sinkCall_stable
#guard_axioms absorbEnd_ret
#guard_axioms sinkAt3_of
#guard_axioms sinkAt2_segN

end ProverAsm.Commit.X64.Keep
