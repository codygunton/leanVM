module

public import ProverX64V3Clmul.Execute.ExecOnce.Statics
public import ProverX64V3Clmul.Execute.ExecOnce.WalkKit
public import ProverX64V3Clmul.Execute.ExecOnce.Call0
import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the walk's shared reads at `segments::run`'s call

`eoReads c pb` is the one definition of the walk's kit's shared reads (`MemWalkKit.reads`, through
`WalkMem.fixedKit`) at `execute_once`'s calls of `segments::run` and `walk::<Mem>`: every byte of

- the `Program`: its 216 bytes and its heap's blocks (`programBlocks`: the ops, the hints, the hints'
  names, the arms' sizes, the sites);
- the witness's elements' blocks (`elemsBlocks`: the streams' entries);
- the plan: its words `8` to `80` in the frame (`planAt`) and its buffers `pb` (`at`, the lists, the
  hints' streams), blocks of the function's own.

What each reader asks of it:

- `eoReads_program`: the program's bytes are among them, so the hints' names' (`HintNames`) are;
- `eoReads_off_ro`: none is a byte of the image's read-only data (`segRunImageRegions`): the `hK` of
  `SegRunPlaced.of_statics` and the `roReads` of `SegRunPre`. The names are no exception: a hint owns
  its name (`String`), so its bytes are a live block's, which `ExecOnceStatics.offLive` puts off
  every region of the image;
- `eoReads_got`: none is a GOT slot's (`readsGot`);
- `eoReads_ok`: each is data memory, none of the runtime's, off the call's stack (`readsOk`, but its
  last conjunct, off `TABLE`'s memory).

`KitCaller` names what the caller's blocks need beyond `Entry`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.End (programBlocks elemsBlocks)
open ProverX64V3Clmul.Execute.SegRun (Fr inRange_addr)

@[expose] public section

/-- The plan's address: RSI at `segments::run`'s call (`600` of region `0`, `call_c1216_2`). -/
def planAt (c : Call) : BitVec 64 := c.fr.base + 600#64

/-- **The caller's blocks the walk reads**: the program's and the witness's elements'. -/
def callerBlks (c : Call) : List Region :=
  programBlocks c.m0.dmem c.prog ++ elemsBlocks c.m0.dmem c.wit 0 c.n

/-- **The walk's shared reads**, the plan's buffers `pb`. -/
def eoReads (c : Call) (pb : List Region) (q : BitVec 64) : Prop :=
  InRange c.prog 216 q ∨ InRegions (callerBlks c) q ∨ InRange (planAt c + 8#64) 72 q ∨ InRegions pb q

/-- **The walk's kit at `execute_once`'s calls**: its shared reads `eoReads`, its rows' half `H`. The
lemmas below on `eoReads` are on this kit's `reads`, which is `eoReads c pb` by definition. -/
abbrev eoKit (c : Call) (pb : List Region) (H : WalkMem.HeldLaws) : WalkMem.MemWalkKit :=
  WalkMem.fixedKit (eoReads c pb) H

/-- **What the shared reads need of the caller**: the program's and the witness's blocks live and off
the call's stack, the program's 216 bytes off the GOT slots. OPEN hypotheses. Producers:
`ExecuteOncePre` for the program's blocks (`programAt`'s `bl`, live and off the stack). It lacks two
facts: the witness's blocks are live (its `WitnessIn` puts them off the stack only; `start`'s post has
them, `Owned … wBlocks`, and `cpu::prove`'s pre drops it), and the program's bytes are off the GOT
slots (as `Entry.resGot`, the caller's object). -/
structure KitCaller [Kraken.Labels] (c : Call) : Prop where
  live : ∀ b ∈ callerBlks c, b ∈ c.σ.live
  offStack : ∀ b ∈ callerBlks c, ∀ i < b.2, ¬ scratchRet c.m0 (c.S + frameSize) (b.1 + BitVec.ofNat 64 i)
  progGot : GotApart c.prog 216

end

public section

/-- No byte is in two ranges that are apart. -/
private theorem not_both {a b q : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hap : Apart a n b k) (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at h1
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb] at h2
  clear ha hb
  unfold Apart at hap
  omega

/-! The numbers of the function's stack, over variables: `r` the entry's RSP, `s` the callees' stack, `f` the
frame, `b` its base. -/

private theorem stk_fits {r s f : Nat} (h1 : s + f ≤ r) (h2 : r + 8 ≤ 2 ^ 64) :
    r - (s + f) + (s + f + 8) ≤ 2 ^ 64 := by
  omega

private theorem stk_plan {r s f b x : Nat} (h1 : s + f ≤ r) (h4 : b = r - f) (hf : 672 ≤ f)
    (h5 : b + 608 ≤ x) (h6 : x < b + 680) : r - (s + f) ≤ x ∧ x < r - (s + f) + (s + f + 8) := by
  omega

private theorem stk_call {r s f b x t : Nat} (h1 : s + f ≤ r) (h4 : b = r - f) (hT : t ≤ s)
    (h : b - t ≤ x ∧ x < b - t + (t + 8)) :
    (r - (s + f) ≤ x ∧ x < r - (s + f) + (s + f + 8)) ∧ x < b + 8 := by
  omega

section
variable [Kraken.Labels] {c : Call} {q : BitVec 64}

/-- The stack below the entry's RSP, as numbers. -/
private theorem rsp_nums (he : Entry c) : c.S + frameSize ≤ (rspOf c.m0).toNat ∧
    (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat = (rspOf c.m0).toNat - (c.S + frameSize) ∧
    c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := he.ok.rsp_toNat

/-- The plan's words lie in the frame, past its first `608` bytes. -/
theorem plan_nums (he : Entry c) (h : InRange (planAt c + 8#64) 72 q) :
    c.fr.base.toNat + 608 ≤ q.toNat ∧ q.toNat < c.fr.base.toNat + 680 := by
  obtain ⟨h1, h2, -, h4⟩ := rsp_nums he
  have hF : frameSize = 2896 := rfl
  have e : planAt c + 8#64 = c.fr.base + BitVec.ofNat 64 608 := by
    unfold planAt
    rw [BitVec.add_assoc, show 600#64 + 8#64 = 608#64 by decide]
  have hb : (c.fr.base + BitVec.ofNat 64 608).toNat = c.fr.base.toNat + 608 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 608 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  rw [e, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb]; omega), hb] at h
  omega

/-- The plan's words are bytes of the function's stack. -/
theorem plan_stack (he : Entry c) (h : InRange (planAt c + 8#64) 72 q) :
    scratchRet c.m0 (c.S + frameSize) q := by
  obtain ⟨h1, h2, h3, h4⟩ := rsp_nums he
  obtain ⟨h5, h6⟩ := plan_nums he h
  unfold scratchRet
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h3]; exact stk_fits h1 h2), h3]
  exact stk_plan h1 h4 (by decide) h5 h6

/-- A byte of the callee's stack at a call from the frame's base is the function's, below the
frame's `8`. -/
theorem call_stack (he : Entry c) {m : MachineData} (hsp : rspOf m = c.fr.base) {T : Nat}
    (hT : T ≤ c.S) (h : scratchRet m T q) :
    scratchRet c.m0 (c.S + frameSize) q ∧ q.toNat < c.fr.base.toNat + 8 := by
  obtain ⟨h1, h2, h3, h4⟩ := rsp_nums he
  have hF : frameSize = 2896 := rfl
  have hb : (c.fr.base - BitVec.ofNat 64 T).toNat = c.fr.base.toNat - T := by
    have hx := c.fr.base.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : T < 2 ^ 64)]
    have e : 2 ^ 64 - T + c.fr.base.toNat = c.fr.base.toNat - T + 2 ^ 64 := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  unfold scratchRet at h ⊢
  rw [hsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hb]; omega), hb] at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h3]; exact stk_fits h1 h2), h3]
  exact stk_call h1 h4 hT h

omit [Kraken.Labels] in
/-- A byte of data memory at the entry, none of the runtime's, is not heap. -/
theorem not_heapish (h1 : (c.m0.dmem.get? q).isSome) (h2 : ¬ c.σ.own q) : ¬ c.fr.Heapish q := by
  rintro (h | h)
  · exact h2 h
  · have h' : (c.m0.dmem.get? q).isNone := h
    rw [Option.isNone_iff_eq_none.mp h'] at h1
    exact absurd h1 (by decide)

omit [Kraken.Labels] in
/-- **The program's bytes are among the shared reads**, so its hints' names' are. -/
theorem eoReads_program {pb : List Region}
    (h : InRange c.prog 216 q ∨ InRegions (programBlocks c.m0.dmem c.prog) q) : eoReads c pb q := by
  rcases h with h | ⟨b, hb, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨b, List.mem_append_left _ hb, h⟩)

/-- **The shared reads are off the GOT slots** (`readsGot`). -/
theorem eoReads_got (he : Entry c) (hc : KitCaller c) {σ' : RtState} {bl pb : List Region}
    {m : MachineData} (hrt : c.fr.RtNow σ' bl m) (hpb : ∀ b ∈ pb, b ∈ bl) :
    ∀ p, eoReads c pb p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  intro p hp l hl i hi e
  rw [e] at hp
  rcases hp with h | ⟨b, hb, h⟩ | h | ⟨b, hb, h⟩
  · exact hc.progGot l hl i hi h
  · exact he.ok.2.2.2.2.1.2.1 b (hc.live b hb) l hl i hi h
  · exact he.ok.2.2.2.2.2 l hl i hi (plan_stack he h)
  · exact hrt.at'.2.2.2.1 b ((hrt.live b).2 (.inl (hpb b hb))) l hl i hi h

/-- **The shared reads are data memory, none of the runtime's and off the call's stack** at a call
from the frame's base with `T` bytes of stack (`readsOk` but for `TABLE`). -/
theorem eoReads_ok (he : Entry c) (hc : KitCaller c) {σ' : RtState} {bl pb : List Region}
    {m : MachineData} (hrt : c.fr.RtNow σ' bl m) (hpb : ∀ b ∈ pb, b ∈ bl)
    (hk : Kept c.m0.dmem m.dmem) (hsp : rspOf m = c.fr.base) {T : Nat} (hT : T ≤ c.S) :
    ∀ p, eoReads c pb p → (m.dmem.get? p).isSome ∧ ¬ σ'.own p ∧ ¬ scratchRet m T p := by
  -- a byte of the caller's
  have key : ∀ p, (c.m0.dmem.get? p).isSome → ¬ c.σ.own p → ¬ scratchRet c.m0 (c.S + frameSize) p →
      (m.dmem.get? p).isSome ∧ ¬ σ'.own p ∧ ¬ scratchRet m T p := fun p h1 h2 h3 ↦
    ⟨hk p h1, fun ho ↦ not_heapish h1 h2 (hrt.own p ho), fun hs ↦ h3 (call_stack he hsp hT hs).1⟩
  rintro p (h | ⟨b, hb, h⟩ | h | ⟨b, hb, h⟩)
  · obtain ⟨hm, hnw, hap, ho⟩ := he.prog
    obtain ⟨i, hi, e⟩ := inRange_addr h
    have hstk : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) := by
      obtain ⟨h1, h2, h3, -⟩ := rsp_nums he
      unfold NoWrap
      rw [h3]
      exact stk_fits h1 h2
    refine key p ?_ ?_ fun hs ↦ not_both hstk hnw hap hs h
    · rw [e]; exact hm i hi
    · rw [e]; exact ho i hi
  · have hla := he.ok.2.2.1
    have hbm := hla.2.2 b (hc.live b hb)
    obtain ⟨i, hi, e⟩ := inRange_addr h
    rw [e]
    exact key _ (hbm.1 i hi) (hla.1 b (hc.live b hb) i hi) (hc.offStack b hb i hi)
  · have hs := plan_stack he h
    refine ⟨he.ok.mapped_scratchRet hk hs, fun ho ↦ he.ok.not_scratchRet_of_heapish (hrt.own p ho) hs,
      fun hs' ↦ ?_⟩
    have h1 := (call_stack he hsp hT hs').2
    have h2 := (plan_nums he h).1
    omega
  · obtain ⟨i, hi, e⟩ := inRange_addr h
    refine ⟨hrt.mapped (hpb b hb) h, ?_, fun hs ↦ ?_⟩
    · rw [e]; exact (hrt.safe (hpb b hb) hi).1
    · refine he.ok.not_scratchRet_of_heapish ?_ (call_stack he hsp hT hs).1
      rw [e]; exact hrt.heapish (hpb b hb) i hi

end

/-- **The shared reads are off the image's read-only data** (`hK` of `SegRunPlaced.of_statics`, the
`roReads` of `SegRunPre`): the program is an object and its blocks and the witness's live blocks
of the entry, which the statics lie off; the plan is in the stack; the plan's buffers are blocks
handed out since, whose bytes were the runtime's or no data memory at the entry, and the statics are
neither. -/
theorem eoReads_off_ro [Host] {c : Call} (he : Entry c) (hc : KitCaller c) {objs : List Region}
    (hS : ExecOnceStatics c.σ c.m0.dmem (stackRegion c.m0 (c.S + frameSize)) objs)
    (hprog : (c.prog, 216) ∈ objs) {σ' : RtState} {bl pb : List Region} {m : MachineData}
    (hrt : c.fr.RtNow σ' bl m) (hpb : ∀ b ∈ pb, b ∈ bl) :
    ∀ p, InRegions segRunImageRegions p → ¬ eoReads c pb p := by
  rintro p ⟨r, hr, hin⟩ (h | ⟨b, hb, h⟩ | h | ⟨b, hb, h⟩)
  · exact not_both (hS.noWrap r hr) he.prog.2.1 (hS.offObjs r hr _ hprog) hin h
  · have hbl := hc.live b hb
    exact not_both (hS.noWrap r hr) (he.ok.2.2.1.2.2 b hbl).2.1 (hS.offLive r hr b hbl) hin h
  · have hstk : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) := by
      obtain ⟨h1, h2, h3, -⟩ := rsp_nums he
      unfold NoWrap
      rw [h3]
      exact stk_fits h1 h2
    exact not_both (hS.noWrap r hr) hstk (hS.offStack r hr) hin (plan_stack he h)
  · obtain ⟨i, hi, e⟩ := inRange_addr h
    obtain ⟨j, hj, e'⟩ := inRange_addr hin
    refine not_heapish (c := c) (q := p) ?_ (hS.notOwned p ⟨r, hr, hin⟩) ?_
    · rw [e']; exact hS.mapped r hr j hj
    · rw [e]; exact hrt.heapish (hpb b hb) i hi

#guard_axioms eoReads_off_ro
#guard_axioms eoReads_got
#guard_axioms eoReads_ok

end

end ProverX64V3Clmul.Execute.ExecOnce
