module

public import ProverAsm.Contract.Prove.HoldEntry
public import ProverAsm.Contract.Prove.ReadyStart
public import ProverAsm.Contract.Prove.StartStaticsAt
import ProverAsm.Heavy

/-!
# More bytes held from Prove's entry to `cpu::prove`'s call

The code before `cpu::prove` keeps each held set (`HoldEntry`). `EntryImage.sharedHold` has the bytes that `proveImageAll` fixes and the shared memory. A later stage can read more of the
loaded program. `X` is a set of such bytes.

- `ExtraAt`: what is asked of `X` at an entry: data memory, off the runtime, the live blocks, the call's objects and stack, the GOT slots, and the statics and thread-locals that `start` writes;
- `HoldSet.with`: the held set with `X`; `ExtraAt.entry`: it is held where the first set is;
- `ExtraAt.restart`: `X` is so at the entry restarted at `start`'s return, with the same bytes;
- `ExtraKept`: what is known of `X` at `cpu::prove`'s call; `ExtraAt.call`: the first set's `CpuProveHeldPre`, and `ExtraKept`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.StartK (startWrites)
open EntryImage

@[expose] public section

/-- The held set `H` with the bytes `X`, which are in no live block. -/
def _root_.ProverAsm.Runtime.HoldSet.with (H : HoldSet) (X : BitVec 64 → Prop) : HoldSet := { H with F := fun q ↦ H.F q ∨ X q }

/-- **The bytes `X` at a call** from `m` with the runtime at `σ`: data memory, none of the runtime's, of a live block or of the call's objects (`OffRun`), off the GOT slots and off what
`start` writes. -/
structure ExtraAt [Kraken.Labels] (X : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (n unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  mapped : ∀ q, X q → (m.dmem.get? q).isSome
  off : ∀ q, X q → OffRun σ n unit R buf cap m q
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ X (gotAddr l + BitVec.ofNat 64 i)
  start : ∀ q, X q → ¬ InRegions (startWrites tb) q

/-- **The bytes `X` at `cpu::prove`'s call** from `m` with the runtime at `σ` and `S` bytes of stack: as in the memory `d`, none of the runtime's or of a live block, off the stack and off
the call's three objects. -/
structure ExtraKept (X : BitVec 64 → Prop) (d : DataMem) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  same : ∀ q, X q → m.dmem.get? q = d.get? q
  mapped : ∀ q, X q → (m.dmem.get? q).isSome
  off : ∀ q, X q → OffRun σ S 0 (fun _ ↦ False) 0 0 m q
  objs : OffObjs X [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)]

end

public section

theorem ExtraAt.none [Kraken.Labels] {tb : BitVec 64} {σ : RtState} {n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m : MachineData} :
    ExtraAt (fun _ ↦ False) tb σ n unit R buf cap m := ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ _ _ _ h ↦ h, fun _ h ↦ h.elim⟩

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R X : BitVec 64 → Prop} {tb : BitVec 64} {H : HoldSet}

/-- **The set with `X` is held at the entry.** -/
theorem ExtraAt.entry (h : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0) (he : EntryBase b x R) (hh : HoleUnmapped b.m0.dmem) (K : HoldEntry b H R) :
    HoldEntry b (H.with X) R where
  mem := K.mem
  held := {
    same := fun q hq ↦ hq.elim (K.held.same q) fun _ ↦ congrArg (·.get? q) K.mem.symm
    mapped := fun q hq hn ↦ hq.elim (K.held.mapped q · hn) fun hq ↦ by
      show (H.d₀.get? q).isSome
      rw [K.mem]
      exact h.mapped q hq
    hole := fun q hq hx ↦ hq.elim (K.held.hole q · hx) fun _ ↦ by
      show (H.d₀.get? q).isNone
      rw [K.mem]
      exact hh q hx
    own := fun q hq hn ↦ hq.elim (K.held.own q · hn) fun hq ↦ (h.off q hq).1
    vis := fun c hc hL i hi hq ↦ hq.elim (K.held.vis c hc hL i hi) fun hq ↦ (h.off _ hq).2.1 c hc (inRange_offset hi)
    hid := fun c hc ↦
      have h1 := K.held.hid c hc
      ⟨h1.1, h1.2.1, fun i hi ↦ ⟨.inl (h1.2.2 i hi).1, (h1.2.2 i hi).2⟩⟩
    disj := K.held.disj
    threads := K.held.threads }
  objs := fun o ho i hi hq ↦ hq.elim (K.objs o ho i hi) fun hq ↦ by
    refine (h.off _ hq).2.2 ?_
    simp only [ProverX64V3Clmul.Shim.Ctx.callObjs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · refine .inr (.inr (.inr ?_))
      rw [scratchRet, show rspOf b.m0 - BitVec.ofNat 64 (frameSize + b.S) = b.base - BitVec.ofNat 64 b.S by
        rw [ProverX64V3Clmul.Shim.Ctx.base, BitVec.ofNat_add, BitVec.sub_sub], Nat.add_comm frameSize]
      exact inRange_offset hi
    · obtain ⟨-, -, -, A, pI, pH, pA, pNB, pNL, pS, pE, pV, -, hw, -⟩ := he.input
      refine .inl (words_area hw ?_).1
      have h6 : (ProverAsm.Statement.publicInputWords x.input).length = 6 := rfl
      simp only [List.length_append, List.length_cons, List.length_nil, h6]
      exact hi
    · exact .inr (.inl (inRange_offset hi))
    · refine .inr (.inr (.inl ?_))
      rw [Nat.one_mul]
      exact inRange_offset hi
  got := fun l hl i hi hq ↦ hq.elim (K.got l hl i hi) (h.got l hl i hi)
  statics := K.statics
  areas := fun p hp hq ↦ hq.elim (K.areas p hp) fun hq ↦ hole_isSome hh (h.mapped p hq)

/-- **`X` at another entry of the same call**, after `start`: the same bytes, with the same facts. -/
theorem ExtraAt.restart {σ σ' : RtState} {n unit : Nat} {buf : BitVec 64} {cap : Nat} {m : MachineData} {d : DataMem} (h : ExtraAt X tb σ n unit R buf cap m)
    (S : StartStep tb σ σ' m.dmem d) : ExtraAt X tb σ' n unit R buf cap { m with dmem := d } ∧ ∀ q, X q → d.get? q = m.dmem.get? q := by
  refine ⟨⟨fun q hq ↦ (S.keep q (h.mapped q hq) (h.off q hq).1).1, fun q hq ↦ ?_, h.got, h.start⟩, fun q hq ↦ S.same q (h.mapped q hq) (h.off q hq).1 (h.start q hq)⟩
  obtain ⟨h1, h2, h3⟩ := h.off q hq
  refine ⟨(S.keep q (h.mapped q hq) h1).2, fun c hc hin ↦ ?_, h3⟩
  rcases S.new c hc with hc | hn
  · exact h2 c hc hin
  · refine (hn q hin).elim h1 fun hn ↦ ?_
    have := h.mapped q hq
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- **At `cpu::prove`'s call**: the first set is held there, and `X` is as at the entry. -/
theorem ExtraAt.call {PR : ProgramRepr} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {m : MachineData}
    (h : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem) (K : HoldEntry b H R) (hp : CpuProveHeldPre (H.with X) PR b.rt b.S σ x program bl ρ m) :
    CpuProveHeldPre H PR b.rt b.S σ x program bl ρ m ∧ ExtraKept X b.m0.dmem b.S σ m := by
  obtain ⟨hpre, hat, hobj, hbl, hw⟩ := hp
  have hx : ∀ {q}, X q → (H.with X).F q := .inr
  have hn : ∀ {q}, X q → ¬ InHole q := fun hq ↦ hole_isSome hh (h.mapped _ hq)
  have hs : ∀ q, X q → m.dmem.get? q = b.m0.dmem.get? q := fun q hq ↦ (hat.same q (hx hq)).trans (congrArg (·.get? q) K.mem)
  refine ⟨⟨hpre, {
      same := fun q hq ↦ hat.same q (.inl hq)
      mapped := fun q hq ↦ hat.mapped q (.inl hq)
      hole := fun q hq ↦ hat.hole q (.inl hq)
      own := fun q hq ↦ hat.own q (.inl hq)
      vis := fun c hc hL i hi hq ↦ hat.vis c hc hL i hi (.inl hq)
      hid := fun c hc ↦ ⟨(hat.hid c hc).1, (hat.hid c hc).2.1, (K.held.hid c hc).2.2⟩
      disj := hat.disj
      threads := hat.threads
      stack := fun q hq ↦ hat.stack q (.inl hq)
      got := K.got }, fun o ho i hi hq ↦ hobj o ho i hi (.inl hq), hbl, hw⟩,
    hs, fun q hq ↦ by rw [hs q hq]; exact h.mapped q hq, fun q hq ↦ ⟨hat.own q (hx hq) (hn hq), fun c hc hin ↦ ?_, ?_⟩, fun o ho i hi hq ↦ hobj o ho i hi (hx hq)⟩
  · by_cases hL : c ∈ H.L
    · exact (h.off q hq).2.1 c (K.held.hid c hL).1 hin
    · obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact hat.vis c hc hL i hi (hx hq)
  · rintro (hq' | hq' | hq' | hq')
    · exact hq'
    · exact hobj.range (b := (reg m .rsi, 216)) (by simp) q (hx hq) (Nat.lt_of_lt_of_le hq' (show 32 ≤ 216 by decide))
    · unfold InRange at hq'
      omega
    · exact hat.stack q (hx hq) hq'

end

end

#guard_axioms ExtraAt.entry
#guard_axioms ExtraAt.restart
#guard_axioms ExtraAt.call

end ProverAsm.Contract.Prove
