module

public import ProverX64V3Clmul.Hints.LogMiss.Exec
public import ProverX64V3Clmul.Hints.Find.Spec
public import ProverX64V3Clmul.Hints.IndexNew

/-!
# `GPow::log_miss`: the call, and what its run keeps

A call of `GPow::log_miss` (`Call`): the runtime, the stack `S` its callees get (`find` and
`insert` at `S + 32`, `extend` at `S`), the runtime's state, the table `t0` in the blocks `h0`,
`bounded_dlog`'s table `tb0`, the entry state. Its entry's facts are `Ctx`: `LogMissSpec`'s
precondition at `S + extendFrame`.

The callees run from the frame's base `F = E - 48` (`E` the entry's RSP), with `S + extendFrame`
bytes of stack below it. `Carry c σ h t tb d` is what the run keeps from the entry to a state `d`,
the table `t` in the blocks `h`, `bounded_dlog`'s table `tb`, the runtime at `σ`:

- `fr`: the run's effect on the runtime: memory changed only on the entry's stack and in bytes
  given to the runtime (`Gg`: the `GPow`, `bounded_dlog`'s table, and the bytes that were the
  runtime's, unmapped, or an old block's at the entry, `FreshB`);
- `pu`: the pushed registers and the return address;
- the table (`GPowAt`), sound, its blocks live, apart from the stack, the `GPow`, `TABLE` and its
  blocks, and the constants, each of their bytes fresh;
- the live blocks the entry's less the old ones, plus the table's and the ones `bounded_dlog`'s
  table gained (`LiveSwap`), and `bounded_dlog`'s table as `DlogTableAt` has it.

`Carry.post` turns it, at the return, into `GPowPost`.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints

@[expose] public section

/-- A call of `GPow::log_miss`. -/
structure Call where
  rt : Runtime
  S : Nat
  σ0 : RtState
  h0 : GPowHdr
  t0 : GPow
  tb0 : Option GPowHdr
  m0 : MachineData

namespace Call

variable (c : Call)

/-- The call's stack, below RSP. -/
abbrev N : Nat := c.S + extendFrame + logMissFrame
/-- The callees' stack, below the frame's base. -/
abbrev n : Nat := c.S + extendFrame
/-- `self`. -/
abbrev a : BitVec 64 := reg c.m0 .rdi
/-- The entry's RSP. -/
abbrev E : BitVec 64 := rspOf c.m0
/-- The frame's base, the callees' RSP: the return slot of the calls. -/
abbrev F : BitVec 64 := rspOf c.m0 - 48#64
/-- The old blocks. -/
abbrev old : List Region := c.h0.blocks c.t0
/-- `x`. -/
abbrev x : K := ⟨UInt64.ofBitVec (reg c.m0 .rsi)⟩
/-- `bound`. -/
abbrev bound : Nat := (reg c.m0 .rdx).toNat

end Call

variable [Kraken.Labels]

/-- **The entry's facts**: `LogMissSpec`'s precondition at `S + extendFrame`, and `48 ≤ S`. -/
structure Ctx (c : Call) : Prop where
  pre : GPowPre c.rt c.N c.σ0 c.h0 c.t0 c.m0
  bnd : c.bound ≤ maxIndex
  tab : DlogTableAt c.σ0 c.m0.dmem c.tb0
  toff : TableOffStack c.m0 c.N
  vt : VtableAt c.m0.dmem
  voff : VtableOffStack c.σ0 c.m0 c.N
  ct : ConstsOffTable
  offt : OffTable c.tb0 ((c.a, gpowBytes) :: c.old)
  tbstk : TableBlocksOffStack c.tb0 c.m0 c.N
  hS : 48 ≤ c.S

/-- A byte of a block handed out during the run: the runtime's, unmapped, or an old block's, at the
entry. -/
def FreshB (c : Call) (p : BitVec 64) : Prop :=
  c.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.old p

/-- What the run gave the runtime: the `GPow`'s bytes, fresh ones, and `bounded_dlog`'s table. -/
def Gg (c : Call) (tb : Option GPowHdr) (p : BitVec 64) : Prop :=
  InRange c.a gpowBytes p ∨ FreshB c p ∨ TableMem tb p

/-- **The frame in `d`**: the four callee-saved registers pushed from the frame's base, and the
return address kept. -/
structure Pushed (c : Call) (d : DataMem) : Prop where
  rbx : WordAt d (c.F + BitVec.ofNat 64 16) 8 (reg c.m0 .rbx).toNat
  r14 : WordAt d (c.F + BitVec.ofNat 64 24) 8 (reg c.m0 .r14).toNat
  r15 : WordAt d (c.F + BitVec.ofNat 64 32) 8 (reg c.m0 .r15).toNat
  rbp : WordAt d (c.F + BitVec.ofNat 64 40) 8 (reg c.m0 .rbp).toNat
  ret : ∀ j < 8, d.get? (c.E + BitVec.ofNat 64 j) = c.m0.dmem.get? (c.E + BitVec.ofNat 64 j)

/-- **What the run keeps.** -/
structure Carry (c : Call) (σ : RtState) (h : GPowHdr) (t : GPow) (tb : Option GPowHdr)
    (d : MachineData) : Prop where
  fr : Frame c.rt c.σ0 σ (scratch c.m0 c.N) (Gg c tb) c.m0 d
  kept : KeptOff (fun p ↦ c.σ0.own p ∨ InRegions c.old p) c.m0.dmem d.dmem
  pu : Pushed c d.dmem
  gp : GPowAt d.dmem c.a h t
  inv : t.Inv
  live : BlocksLive σ d.dmem (h.blocks t)
  disj : Disjoint (stackRegion c.m0 c.N :: (c.a, gpowBytes) :: h.blocks t)
  own : NotOwned σ [(c.a, gpowBytes)]
  swap : LiveSwap c.σ0 σ c.old (h.blocks t ++ tableNew c.tb0 tb)
  fresh : ∀ b ∈ h.blocks t, ∀ j < b.2, FreshB c (b.1 + BitVec.ofNat 64 j)
  coff : ConstsOff (h.blocks t)
  tab : DlogTableAt σ d.dmem tb
  step : TableStep c.tb0 tb
  hand : HandedAll c.N c.σ0 σ c.m0 d (tableNew c.tb0 tb)
  offt : OffTable tb ((c.a, gpowBytes) :: h.blocks t)
  tbstk : TableBlocksOffStack tb c.m0 c.N
  hole : HoleKept c.m0 d

end

/-! ## Generic facts -/

public section

/-- A byte of a range apart from another is not the other's. -/
theorem not_in_of_apart {a b p : BitVec 64} {n m : Nat} (hap : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hp : InRange b m p) : ¬ InRange a n p := fun h ↦
  FindProof.not_both hap ha hb h hp

/-- A byte of a non-wrapping range is its start plus an offset below its size. -/
theorem inRange_elim {a q : BitVec 64} {n : Nat} (hq : InRange a n q) :
    ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨_, (IndexNewProof.eq_add_of_inRange hq).2, (IndexNewProof.eq_add_of_inRange hq).1⟩

/-- **Apart by a property**: the bytes of one range have it, none of the other's. -/
theorem apart_of_pred {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (ha : NoWrap a n)
    {P : BitVec 64 → Prop} (hA : ∀ i < n, ¬ P (a + BitVec.ofNat 64 i))
    (hB : ∀ j < n', P (b + BitVec.ofNat 64 j)) : Apart a n b n' :=
  apart_of_notIn hn hn' ha fun j hj hin ↦ by
    obtain ⟨i, hi, he⟩ := inRange_elim hin
    exact hA i hi (he ▸ hB j hj)

/-- The tail of a disjoint list. -/
theorem Disjoint.tail {r : Region} {rs : List Region} (h : Disjoint (r :: rs)) : Disjoint rs :=
  ⟨fun b hb ↦ h.1 b (List.mem_cons_of_mem _ hb), h.2.of_cons⟩

/-- Two live blocks, distinct, are apart. -/
theorem apart_of_live {σ : RtState} (hd : LiveDisjoint σ) {b b' : Region} (hb : b ∈ σ.live)
    (hb' : b' ∈ σ.live) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 := by
  unfold LiveDisjoint at hd
  generalize σ.live = l at hd hb hb'
  induction l with
  | nil => simp at hb
  | cons y l ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 hb with rfl | hb1
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact absurd rfl hne
      · exact hd.1 _ hb1'
    · rcases List.mem_cons.1 hb' with rfl | hb1'
      · exact Or.symm (hd.1 _ hb1)
      · exact ih hd.2 hb1 hb1'

/-- The table's new blocks of two steps in turn. -/
theorem tableNew_trans {tb0 tb tb' : Option GPowHdr} (h1 : TableStep tb0 tb) (h2 : TableStep tb tb') :
    tableNew tb0 tb' = tableNew tb0 tb ++ tableNew tb tb' := by
  cases tb0 with
  | some g0 =>
    obtain rfl := h1 rfl
    obtain rfl := h2 rfl
    rfl
  | none =>
    cases tb with
    | none => cases tb' <;> rfl
    | some g =>
      obtain rfl := h2 rfl
      simp [tableNew]

theorem TableStep.trans {tb0 tb tb' : Option GPowHdr} (h1 : TableStep tb0 tb) (h2 : TableStep tb tb') :
    TableStep tb0 tb' := fun h ↦ by
  have := h1 h
  rw [h2 (by rw [this]; exact h), this]

/-- `TABLE`'s memory grows along the steps. -/
theorem TableMem.mono [Kraken.Labels] {tb tb' : Option GPowHdr} (h : TableStep tb tb') {p : BitVec 64}
    (hp : TableMem tb p) : TableMem tb' p := by
  rcases hp with hp | ⟨g, rfl, hp⟩
  · exact .inl hp
  · exact .inr ⟨g, h rfl, hp⟩

/-- A byte of a block the table gained is the table's. -/
theorem tableMem_of_new [Kraken.Labels] {tb0 tb : Option GPowHdr} {b : Region} (hb : b ∈ tableNew tb0 tb)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : TableMem tb q := by
  cases tb0 with
  | some => exact absurd hb (by simp [tableNew])
  | none =>
    cases tb with
    | none => exact absurd hb (by simp [tableNew])
    | some g => exact .inr ⟨g, rfl, b, hb, hq⟩

theorem tableNew_self (tb : Option GPowHdr) : tableNew tb tb = [] := by
  cases tb <;> rfl

variable [Kraken.Labels]

/-- A `Frame` whose gifts are the runtime's, unmapped, or `G'`. -/
theorem Frame.weakenG {rt : Runtime} {σ σ' : RtState} {W G G' : BitVec 64 → Prop}
    {m m' : MachineData} (h : Frame rt σ σ' W G m m')
    (hG : ∀ p, G p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G' p) : Frame rt σ σ' W G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨fun p hp hm ↦ hk p (fun h ↦ h.elim (fun h ↦ hp (.inl h)) fun h ↦ (hG p h).elim (fun h ↦ hp (.inl h))
    fun h ↦ h.elim (not_isNone_of_isSome hm) fun h ↦ hp (.inr h)) hm, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hG p h with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact hG p h

end

/-! ## The return -/

public section

variable [Kraken.Labels] {c : Call} {σ : RtState} {h : GPowHdr} {t : GPow} {tb : Option GPowHdr}
  {d : MachineData}

/-- The entry's stack, as numbers. -/
theorem Ctx.T (C : Ctx c) : c.N ≤ (rspOf c.m0).toNat := C.pre.1.1.1

theorem Ctx.top (C : Ctx c) : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := C.pre.1.1.2.1

/-- **At the return**, the run's `GPowPost`, the callee-saved registers restored and every write
on the entry's stack. -/
theorem Carry.post (cr : Carry c σ h t tb d) (hdf : d.df = false)
    (hs : ∀ r, calleeSaved r = true → d.regs.get64 r = c.m0.regs.get64 r) :
    GPowPost c.rt c.N c.σ0 σ c.a c.h0 h c.t0 t (TableMem tb) c.tb0 tb c.m0 d := by
  refine ⟨hdf, ⟨⟨hs, cr.kept⟩, (Frame.weakenG cr.fr fun p hp ↦ ?_).2⟩, cr.own, cr.gp, cr.swap, .inr fun b hb ↦ ?_,
    cr.hand, cr.coff, Disjoint.tail (Disjoint.tail cr.disj), cr.hole⟩
  · rcases hp with hp | (hp | hp | hp) | hp
    · exact .inr (.inr (.inl hp))
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr hp)))
  · obtain ⟨hbl, hbm, hbw⟩ := cr.live b hb
    have hap := List.rel_of_pairwise_cons cr.disj.2 (List.mem_cons_of_mem _ hb)
    have hsnw := cr.disj.1 _ List.mem_cons_self
    refine ⟨hbm, hbw, fun i hi ↦ ⟨cr.fresh b hb i hi, cr.fr.2.2.1.1 b hbl i hi, ?_⟩⟩
    exact not_in_of_apart hap hsnw hbw (inRange_off0 hi)

end

end ProverX64V3Clmul.Hints.LogMissProof
