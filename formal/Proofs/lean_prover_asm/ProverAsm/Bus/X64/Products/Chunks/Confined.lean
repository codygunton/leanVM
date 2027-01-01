module

public import ProverAsm.Bus.X64.Products.Confined
public import ProverAsm.Bus.X64.Products.Chunks.Facts
import ProverAsm.Heavy

/-!
# A `chunks_mut` job's claims, confined

`ChunksRunIn`: the contract of `ChunksJobSpec` in the form that a dispatch over the threads takes (`ClaimRunIn`): each instruction of a claim reads only the job's
words, the constants, the closure's inputs, the GOT slots and the claim's own bytes, and writes only the claim's chunks and its stack. No claim stops.
`FoldScalarRunIn`, `NextLevelRunIn`: the two jobs. `ChunksRunIn.dispatch`: what the dispatch leaves, the claims' chunks as `ChunksView.eff` writes them.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Gkr
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Balance

@[expose] public section

namespace ChunksView

/-- What a claim reads besides its own bytes: the job's words, the constants, the closure's inputs, the GOT slots of the functions that it calls. -/
def Rd [Kraken.Labels] (y : ChunksView) (inputs : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  (∃ w ∈ y.words, InRange w.1 8 q) ∨ RodataBytes q ∨ inputs q ∨ CallGot q

/-- The job's bytes, as in `ChunksJobSpec`. -/
def Bytes [Kraken.Labels] (y : ChunksView) (inputs : BitVec 64 → Prop) (q : BitVec 64) : Prop := y.J q ∨ RodataBytes q ∨ inputs q

/-- The job's invariant, as in `ChunksJobSpec`. -/
def Good [Kraken.Labels] (y : ChunksView) (P : DataMem → Prop) (inputs : BitVec 64 → Prop) (d : DataMem) : Prop :=
  y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧ ∀ p, inputs p ∨ RodataBytes p → ¬ y.Dst p

end ChunksView

/-- **A `for_each_chunks_mut` job's claims, confined** (`ChunksJobSpec`'s parameters), for any set of stops. -/
def ChunksRunIn [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (i : Fin 6) (y : ChunksView) (vt : BitVec 64) (P : DataMem → Prop)
    (inputs : BitVec 64 → Prop) (vals : Nat → List E) : Prop :=
  GotOff (y.Bytes inputs) → ∀ T stop, ClaimRunIn rt S T ⟨y.data, vt, y.tasks, Kraken.label! (trampoline i)⟩ cell (y.Good P inputs) (y.Bytes inputs) (y.eff vals) y.W
    (fun _ ↦ y.Rd inputs) stop

/-- **`fold_scalar`'s job, confined** (`FoldScalarJobSpec`). -/
def FoldScalarRunIn [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : ChunksView) vt (a b p c e : BitVec 64) R fullRows identity values r inputs,
    y.chain = [(y.w0, a.toNat), (a, b.toNat), (b, p.toNat), (off b 8, c.toNat), (c, R), (p, e.toNat)] →
    NoWrap b 16 →
    y.width = 4 * R → y.len = 4 * fullRows → y.dst.toNat % 8 = 0 → Sorted identity → 0 < R →
    2 * fullRows ≤ values.size / 4 → 24 * values.size < 2 ^ 63 →
    ChunksRunIn rt S cell 4 y vt (fun d ↦ FoldWindowEnvAt inputs d e identity values r) inputs
      fun t ↦ (LayerState.foldedRows values r identity (t * R) (min R (fullRows - t * R))).toList

/-- **`next_level`'s job, confined** (`NextLevelJobSpec`). -/
def NextLevelRunIn [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : ChunksView) vt (a h cp : BitVec 64) (cur : List E) inputs,
    y.chain = [(y.w0, a.toNat), (a, h.toNat), (h, cp.toNat), (off h 8, cur.length)] → NoWrap h 16 →
    (∀ p, inputs p → ¬ RodataBytes p) →
    y.width = 512 → y.dst.toNat % 8 = 0 → 4 * y.len ≤ cur.length → 24 * cur.length < 2 ^ 63 →
    ChunksRunIn rt S cell 5 y vt (fun d ↦ EsAt d cp cur) inputs fun t ↦
      (LeanVM.Prover.mulPairsA (LeanVM.Prover.mulPairsA
        (cur.toArray.extract (4 * (y.chunk t).1) (4 * ((y.chunk t).1 + (y.chunk t).2))))).toList

end

public section

namespace ChunksView

variable {y : ChunksView} {vals : Nat → List E}

/-- Claims on other ranges write other chunks. -/
theorem W_apart {c c' : Claim} (h : RangesApart c c') {q : BitVec 64} (hq : y.W c q) : ¬ y.W c' q := by
  obtain ⟨t, h1, h2, h3⟩ := hq
  rintro ⟨t', h1', h2', h3'⟩
  exact chunkAt_apart (by rcases h with h | h <;> omega) h3 h3'

variable [Kraken.Labels] {P : DataMem → Prop} {inputs : BitVec 64 → Prop} {d d' : DataMem}

/-- A claim reads no byte of the destination. -/
theorem Good.rd_dst (h : y.Good P inputs d) (hg : ∀ q, CallGot q → ¬ y.Dst q) {q : BitVec 64} (hq : y.Rd inputs q) : ¬ y.Dst q := by
  rcases hq with ⟨w, hw, hq⟩ | hq | hq | hq
  · obtain ⟨i, hi, rfl⟩ : ∃ i < 8, q = w.1 + BitVec.ofNat 64 i :=
      ⟨(q - w.1).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    exact (h.1.1 w hw).2.2 i hi
  · exact h.2.2.2 q (.inr hq)
  · exact h.2.2.2 q (.inl hq)
  · exact hg q hq

/-- **The invariant speaks of the bytes that a claim reads**, and of which bytes are data memory. -/
theorem Good.congr (h : y.Good P inputs d) (hr : ∀ q, y.Rd inputs q → d'.get? q = d.get? q) (hm : ∀ q, y.Dst q → (d'.get? q).isSome) : y.Good P inputs d' := by
  obtain ⟨⟨hw, hdm, hnw, hpos⟩, hro, hrd, hap⟩ := h
  refine ⟨⟨fun w hw' ↦ ?_, fun i hi ↦ hm _ (inRange_ofNat hi (by omega)), hnw, hpos⟩, fun t ht ↦ ?_, fun d'' hd'' ↦ ?_, hap⟩
  · obtain ⟨h1, h2, h3⟩ := hw w hw'
    exact ⟨h1.of_agree fun i hi ↦ hr _ (.inl ⟨w, hw', inRange_ofNat hi (by decide)⟩), h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hro t ht
    refine ⟨fun i hi ↦ ?_, h2, h3⟩
    rw [hr _ (.inr (.inl ⟨_, List.mem_map_of_mem ht, inRange_ofNat hi (by unfold NoWrap at h2; omega)⟩))]
    exact h1 i hi
  · exact hrd d'' fun p hp ↦ (hd'' p hp).trans (hr p (.inr (.inr (.inl hp))))

end ChunksView

variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {cell wp vt : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
  {i : Fin 6} {y : ChunksView} {P : DataMem → Prop} {inputs : BitVec 64 → Prop} {vals : Nat → List E}

/-- **A dispatch of a `chunks_mut` job**: from the pool's contract, the site (`DispatchAt`), the claims' confined walks, the job's invariant at the call, and the
place of the job's bytes, to the end of the site's wait, as `ClaimRunIn.dispatch`. -/
theorem ChunksRunIn.dispatch (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off ⟨y.data, vt, y.tasks, Kraken.label! (trampoline i)⟩ cell σ lines wp o m slot priv out J₀ I stop)
    (hrun : ChunksRunIn rt S cell i y vt P inputs vals) (hF : y.Fits vals) (hgood : y.Good P inputs m.dmem)
    (hJ : ∀ stk mem, JobPlace (dispOf rt S T tbs off ⟨y.data, vt, y.tasks, Kraken.label! (trampoline i)⟩ cell σ lines 0 m slot priv stop stk mem)
      (y.Bytes inputs) y.Dst) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T ⟨y.data, vt, y.tasks, Kraken.label! (trampoline i)⟩ 0 (y.eff vals) (LateFree σ wp T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have hnw := hgood.1.2.2.1
  have hJ0 := hJ (fun _ ↦ 0) m.dmem
  have hg : ∀ q, CallGot q → ¬ y.Dst q := fun q hq hD ↦ hq.not_apart (hJ0.off q (.inl (.inl hD))).2.2.2.2.1
  have hR : ∀ q, y.Rd inputs q → y.Bytes inputs q ∨ CallGot q := by
    rintro q (h | h | h | h)
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr h
  refine ClaimRunIn.dispatch hd hA (hrun (hJ0.gotOff hA.rtAt.2.2) T stop) ⟨fun c d _ hp ↦ ChunksView.get?_eff_out hF hnw c d hp,
      fun c d d' _ _ hp ↦ ChunksView.get?_eff_in hF hnw c d d' hp, fun c i hi ↦ ⟨fun h ↦ hJ0.cell hi (.inl (.inl (ChunksView.W_dst h))), fun h ↦ ?_⟩⟩
    (fun c c' _ _ hcc q hq ↦ ⟨ChunksView.W_apart hcc hq, fun h ↦ hgood.rd_dst hg h (ChunksView.W_dst hq)⟩)
    (fun stk mem ↦ (hJ stk mem).ok (fun _ ↦ hR) fun _ _ _ h ↦ ChunksView.W_dst h)
    fun c d _ hd' hm ↦ hgood.congr (fun q hq ↦ hd' q (.inl hq)) fun q hq ↦ hm q (.inl (.inl hq))
  exact (hR _ h).elim (hJ0.cell hi) (cell_got hA.there hi)

#guard_axioms ChunksRunIn.dispatch

end

end ProverAsm.Bus.X64.Products
