module

public import ProverX64V3Clmul.Ntt.RowsDisp.Rec
public import ProverAsm.Runtime.ClaimIn
import ProverAsm.Heavy

/-!
# A dispatch of `rows`: the bytes that the job's claims use

`Call.Reads` says of a byte, at the base, that the claims may read it: it is in the frame and the site does not write
it, or it is far from all that changes (`Far`). `Call.Free` is what the pool's contract asks of such a byte at `drain`'s
entry. `DrainEntry.bytes` gives a claim's bytes in each legal memory of the machine, and `DrainEntry.fixed` that the
pool's code reads none of the output.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **A byte off all that changes during the dispatch**, at the base. -/
structure Far (c : Call) (O : BitVec 64 → Prop) (q : BitVec 64) : Prop where
  own : ¬ c.σ.own q
  stack : ¬ scratchRet c.m0 c.S q
  got : GotApart q 1
  scr : ¬ InRegions (c.sc.regions c.T) q
  pool : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  task : q ≠ c.it
  out : ¬ O q
  some : (c.m0.dmem.get? q).isSome

/-- **A byte of the frame**, from RSP plus `8` on, that neither the site nor the code before it writes. -/
def Call.InFrame (c : Call) (X : PubSite) (q : BitVec 64) : Prop :=
  InRange c.fbase 616 q ∧ c.fbase.toNat + 16 ≤ q.toNat ∧ ¬ X.InWr c.fbase q ∧ ¬ X.InPre c.fbase q

/-- **A byte that the claims may read.** -/
def Call.Reads (c : Call) (X : PubSite) (O : BitVec 64 → Prop) (q : BitVec 64) : Prop := c.InFrame X q ∨ Far c O q

/-- **The output's bytes** are none that the pool's code reads. -/
structure OutRo (c : Call) (X : PubSite) (O : BitVec 64 → Prop) : Prop where
  got : ∀ q, O q → GotApart q 1
  ro : 2 ≤ c.T → ∀ q, O q → ¬ ThreadRo q
  vt : ∀ q, O q → ¬ InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q

/-- **A byte that the job may use** at `drain`'s entry `m`, a claim's stack of `S` bytes, the lines `ls`: as at the
site's start (`d0`), data memory, off `drain`'s stack, the runtime's memory, the scratches and the pool's bytes. -/
structure Call.Free (c : Call) (S : Nat) (ls : Nat → BitVec 64 × Nat) (σ : RtState) (d0 : DataMem) (m : MachineData)
    (q : BitVec 64) : Prop where
  same : m.dmem.get? q = d0.get? q
  mapped : (m.dmem.get? q).isSome
  stack : ¬ scratch m (S + drainFrame) q
  off : OffRt σ c.T c.sc.tbs c.sc.off ls q
  pool : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q

/-- The dispatch in the machine's terms, from `drain`'s entry `m`: a claim's stack of `S` bytes, the claims' stacks at
`stk` in the memory `mem`. -/
abbrev Call.disp (c : Call) (X : PubSite) (S : Nat) (σ : RtState) (ls : Nat → BitVec 64 × Nat) (m : MachineData)
    (slot : BitVec 64 → Prop) (stk : Nat → BitVec 64) (mem : DataMem)
    (stop : MachineState → Prop := AtStop) : Disp :=
  dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m slot (fun _ => False) stop stk mem

end

end

public section

section
variable [Host] {Stp : MachineState → Prop} {k S : Nat} {X : PubSite} {c : Call} {O : BitVec 64 → Prop} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {m0 m : MachineData} {o : MachineState} {q : BitVec 64}

namespace DrainEntry

/-- A byte off the call's stack, the runtime, the scratches and the pool at the base may be used. -/
theorem free_off (E : DrainEntry X c k S ls σ m0 o m) (h : PoolSite X c ls σ m0) (hX : X.Ok) (hp : Pre X c)
    (hS : S + drainFrame + 608 ≤ c.S) (h1 : ¬ c.σ.own q) (h2 : ¬ scratchRet c.m0 c.S q) (h3 : GotApart q 1)
    (h4 : ¬ InRegions (c.sc.regions c.T) q)
    (h5 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) (h6 : (c.m0.dmem.get? q).isSome) :
    c.Free S ls σ m0.dmem m q := by
  have L := E.mem.since h hX hp
  have hl : ¬ Loose c.σ c.T c.sc.lines [] c.m0.dmem q := by
    rintro ((hx | hx | ⟨w, hw, hx⟩) | ⟨_, hx, -⟩)
    · exact h1 hx
    · exact ProverAsm.Runtime.not_none_of_some h6 hx
    · exact h4 (line_region hw hx)
    · cases hx
  exact {
    same := E.mem.same q fun hx => hx.elim (fun hx => h2 (hp.fr_stk (hX.inWr hx)))
      fun hx => h5 (.inl (.inl ⟨h.two, .inl hx⟩))
    mapped := L.kept q hl h6
    stack := fun hx => h2 (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1
    off := ⟨fun ho => hl (L.own q ho), h3, fun w hw hx => hx.elim (fun hx => h4 (cell_region hw hx))
      fun hx => hl (L.lines w hw q hx)⟩
    pool := h5 }

/-- A byte of the frame that the site does not write may be read. -/
theorem free_frame (E : DrainEntry X c k S ls σ m0 o m) (h : PoolSite X c ls σ m0) (hp : Pre X c)
    (hS : S + drainFrame + 608 ≤ c.S) (hq : c.InFrame X q) : c.Free S ls σ m0.dmem m q := by
  obtain ⟨h1, h2, h3, -⟩ := hq
  have hs := hp.fr_stk h1
  have ho := h.stack_off hp hs
  exact {
    same := E.mem.same q fun hx => hx.elim h3 fun hx => ho.1 ⟨h.two, .inl hx⟩
    mapped := E.mem.kept q (h.stk q hs)
    stack := fun hx => by
      have := (hp.callee_stk hS E.rsp (BarFix.toRet hx)).2
      omega
    off := ⟨ho.2.2.2.1, ho.2.2.1, ho.2.2.2.2⟩
    pool := fun hP => (hp.pool_off hP).1 hs }

/-- **The claims' bytes may be used.** -/
theorem free (E : DrainEntry X c k S ls σ m0 o m) (h : PoolSite X c ls σ m0) (hX : X.Ok) (hp : Pre X c)
    (hS : S + drainFrame + 608 ≤ c.S) (hO : OutOk c O) (hr : OutRo c X O) (hq : c.Reads X O q ∨ O q) :
    c.Free S ls σ m0.dmem m q := by
  rcases hq with (hq | hq) | hq
  · exact E.free_frame h hp hS hq
  · exact E.free_off h hX hp hS hq.own hq.stack hq.got hq.scr hq.pool hq.some
  · exact E.free_off h hX hp hS (hO.own q hq) (hO.stack q hq) (hr.got q hq) (hO.scr q hq) (hO.pool q hq) (hO.some q hq)

/-- **What a claim uses is its own** at each legal place of the claims' stacks, and it is as at the site's first
directive. -/
theorem bytes (E : DrainEntry X c k S ls σ m0 o m) (h : PoolSite X c ls σ m0) (hX : X.Ok) (hp : Pre X c)
    (hS : S + drainFrame + 608 ≤ c.S) (hO : OutOk c O) (hr : OutRo c X O) {slot : BitVec 64 → Prop}
    {stk : Nat → BitVec 64} {mem : DataMem} {D : Disp} (hD : D = c.disp X S σ ls m slot stk mem Stp) (EA : EntryAt D)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (hq : c.Reads X O q ∨ O q) :
    (¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∧ D.mem.get? q = m0.dmem.get? q := by
  have hJ : JobOk D (fun q => c.Reads X O q ∨ O q) (fun _ _ => False) (fun _ _ => False) := by
    rw [hD]
    refine ⟨fun q hq => (E.free h hX hp hS hO hr hq).mapped, fun q hq => ?_, fun _ _ _ hq => hq.elim,
      fun _ _ _ hq => hq.elim⟩
    have f := E.free h hX hp hS hO hr hq
    obtain ⟨hbar, hid⟩ := free_byte (job := X.job c) (S' := S) (c0 := 0) (stk := stk) (mem := mem) (slot := slot)
      (priv := fun _ => False) (stop := Stp) (md := m) h.two hp.entry (E.mem.since h hX hp) E.rdi f.pool f.off.2.1 id
    exact ⟨f.stack, hid, hbar, f.off⟩
  have hj := hJ.job EA P hq
  have ho := hJ.off q hq
  refine ⟨⟨hj.1, hj.2.2.1, hj.2.2.2, ho.2.2.1, fun w hw hx => ho.2.2.2.2.2 w hw (.inl hx)⟩, hj.2.1.trans ?_⟩
  rw [hD]
  exact (E.free h hX hp hS hO hr hq).same

/-- **The GOT slots that a claim calls through** may be read. -/
theorem got (E : DrainEntry X c k S ls σ m0 o m) {slot : BitVec 64 → Prop} {stk : Nat → BitVec 64} {mem : DataMem}
    {D : Disp} (hD : D = c.disp X S σ ls m slot stk mem Stp) (EA : EntryAt D) (hB : BarFix D)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) {l : Label} (h1 : l ∈ runtimeSyms)
    (h2 : l ≠ "__tls_get_addr") (hq : InRange (gotAddr l) 8 q) :
    ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := by
  have hng : ¬ GotApart q 1 := fun ha => ha l h1 (q - gotAddr l).toNat hq (by
    rw [BarFix.at_off]
    exact BarFix.self q)
  obtain ⟨-, g2, g3⟩ := EA.fix q (.inr (.inr (.inr (.inr (.inr (.inl hng))))))
  have hm : (D.m.dmem.get? q).isSome := by
    rw [hD]
    exact BarFix.mapped (E.rtAt.2.2.1 l h1).1.1 hq
  exact ⟨fun hx => hng ((EA.ok P).loc q hx).1.2.1, P.mapped hm, fun hr => g2 (P.rtMem hr), hB.got l h1 h2 q hq, g3⟩

/-- **No claim writes a byte that the pool's code reads**, `slot` the words of the frame that the wait loads. -/
theorem fixed (E : DrainEntry X c k S ls σ m0 o m) (hp : Pre X c) (hT : 2 ≤ c.T) (hO : OutOk c O)
    (hr : OutRo c X O) {slot : BitVec 64 → Prop} (hsl : ∀ q, slot q → scratchRet c.m0 c.S q) {stk : Nat → BitVec 64}
    {mem : DataMem} (hq : O q) : ¬ Disp.Fixed (c.disp X S σ ls m slot stk mem Stp) q := by
  refine free_write (rt := c.rt) (S' := S) (σ0 := c.σ) (σ := σ) (sc := c.sc) (md := m) (m := c.m0) (job := X.job c)
    (lines := ls) (c0 := 0) (stk := stk) (mem := mem) (priv := fun _ => False) (stop := Stp) (hO.pool q hq)
    (hr.got q hq) (hr.vt q hq) (fun hx => ?_) (fun hx => hO.stack q hq (hsl q hx)) (hr.ro hT q hq)
  rw [show rspOf m = c.fbase from E.rsp] at hx
  exact hO.stack q hq (hp.fr_stk (Nat.lt_of_lt_of_le hx (by decide)))

end DrainEntry

end

end

#guard_axioms DrainEntry.bytes
#guard_axioms DrainEntry.got
#guard_axioms DrainEntry.fixed

end ProverX64V3Clmul.Ntt.RowsDisp
