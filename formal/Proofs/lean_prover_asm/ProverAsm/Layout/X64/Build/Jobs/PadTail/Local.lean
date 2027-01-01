module

public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Trampoline
public import ProverAsm.Runtime.Sites.WitnessBuild

/-!
# The pad tail's dispatch from the pool's one contract (x86-64)

`split_stack`'s pad tail (`chunks_mut(FILL_CHUNK)`, directive `1107`) zeroes the `n` words of the stack at `base`, past
the placed columns.

- `padTailInv_of_mapped`: `PadTailInv` needs only the bytes that the trampoline reads, and the job's bytes mapped;
- `padTail_dispatch`: the dispatch under `DrainSpecMachine`, from the trampoline's confined walk (`padTail_run`), from
the opening of the dispatch to the end of the site's wait;
- `padTail_end`: memory after it: the `n` words are `0`, every other byte as it was, but for the bytes that `drain`
leaves unstated;
- `padTail_value`: those words are the tail's words of `build`'s stack.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.PadTail

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.SplitStackClosure3Closure0 (code)
open ProverAsm.Model.Witness.Columns LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)

public section

/-- **The pad tail's invariant needs only what the trampoline reads, and the job's bytes mapped.** -/
theorem padTailInv_of_mapped {data e v base : BitVec 64} {n : Nat} {d d' : DataMem} (h : PadTailInv data e v base n d)
    (hag : ∀ q, InRegions (padTailReads data e v) q → d'.get? q = d.get? q) (hm : ∀ q, PadTailJ data e v base n q →
    (d'.get? q).isSome) :
    PadTailInv data e v base n d' := by
  obtain ⟨h0, h1, ⟨hb, hw, hn, hvw⟩, hout⟩ := h
  have rd : (data, 8) ∈ padTailReads data e v := by simp [padTailReads]
  have re : (e + 8#64, 8) ∈ padTailReads data e v := by simp [padTailReads]
  have rv : (v, 24) ∈ padTailReads data e v := by simp [padTailReads]
  have hr := hout.2.2.2
  refine ⟨reads_word0 hr hag rd (by decide) h0, reads_word0 hr hag re (by decide) h1,
    ⟨reads_word0 hr hag rv (by decide) hb, reads_word hr hag rv (o := 8) (by decide) hw, reads_word hr hag rv (o := 16)
        (by decide) hn, hvw⟩,
    fun c hc ↦ ⟨fun i hi ↦ hm _ ?_, (hout.1 c hc).2⟩, hout.2⟩
  obtain rfl := List.mem_singleton.1 hc
  have := (hout.1 c hc).2
  unfold NoWrap at this
  exact Ctx.colJ (inRange_ofNat hi (by omega))

/-- **The pad tail's dispatch from the pool's one contract**, from the opening of the dispatch to the end of the site's
wait: the site is at `out`, the wait over, and memory is as `DrainEnd` says. The claims never stop. -/
theorem padTail_dispatch [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S T off : Nat}
    {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) (hS : rt.budget + 48 ≤ S) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {data vt e v base : BitVec 64} {n : Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off (padTailJob data vt n) cell σ lines wp o m slot priv out J₀ I stop)
    (hinv : PadTailInv data e v base n m.dmem)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (padTailJob data vt n) cell σ lines 0 m slot priv stop stk mem)
    (PadTailJ data e v base n)
      (fun _ q ↦ InRegions (padTailReads data e v) q ∨ CallGot q) (wordsW [base] fillChunk n)) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (padTailJob data vt n) 0 (wordsEff [base] fillChunk n zero) (LateFree σ wp T tbs) rt σ
          tbs off
        lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have hout := hinv.2.2.2
  refine words_dispatch hd hA (padTail_run hp rt hS data vt e v base n cell stop) (fun c hc ↦ (hout.1 c hc).2) hout.2.1
    (fun q ⟨c, hc, hq⟩ ↦ ?_) (fun q hq ↦ hq.imp_left fun hq ↦ ⟨Ctx.readsJ hq, fun ⟨c, hc, hin⟩ ↦
      hout.2.2.1 q ⟨_, List.mem_map_of_mem hc, hin⟩ hq⟩) hJ fun _ hag ↦ padTailInv_of_mapped hinv fun q hq ↦
          hag q (.inl hq)
  obtain rfl := List.mem_singleton.1 hc
  exact Ctx.colJ hq

/-- **Memory after the dispatch**: every word `i < n` of the tail is `0`, every other byte is as at `drain`'s call, but
for `drain`'s stack, the pool's counts, `Free` and the runtime's memory. -/
theorem padTail_end [Kraken.Labels] {rt : Runtime} {S T off : Nat} {data vt e v base : BitVec 64} {n : Nat}
    {Free : BitVec 64 → Prop}
    {σ σ' : RtState} {tbs : Nat → BitVec 64} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hinv : PadTailInv data e v base n m.dmem)
    (h : DrainEnd S T (padTailJob data vt n) 0 (wordsEff [base] fillChunk n zero) Free rt σ tbs off lines m m' σ'
    lines') :
    (∀ i < n, (∀ j < 8, ¬ WordsHole S T σ lines Free m (base + BitVec.ofNat 64 (8 * i + j))) →
      WordAt m'.dmem (base + BitVec.ofNat 64 (8 * i)) 8 0) ∧
    ∀ q, ¬ WordsHole S T σ lines Free m q → ¬ InRange base (8 * n) q → m'.dmem.get? q = m.dmem.get? q := by
  have hout := hinv.2.2.2
  obtain ⟨h1, h2⟩ := words_end (fun c hc ↦ (hout.1 c hc).2) hout.2.1 h
  rw [show (padTailJob data vt n).tasks = (n + fillChunk - 1) / fillChunk from rfl, min_tasks_mul (by decide)] at h1 h2
  exact ⟨fun i hi hh ↦ h1 0 (by simp) i hi hh, fun q hq hn ↦ h2 q hq fun ⟨c, hc, hin⟩ ↦
      hn (List.mem_singleton.1 hc ▸ hin)⟩

/-- **The tail is the model's**: on `build`'s branch, word `i` of the tail past the placed columns, `0` after the
dispatch (`padTail_end`), is word `placedTotal + i` of `build`'s stack. -/
theorem padTail_value {κ : Nat} {img : MemoryImage κ} {acc : Rows} {bytecode : List K}
    {L : Protocol.Verifier.Layout} (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode) {r : Run} (hr : RunAgrees img acc r)
    {fill : Nat → Nat → Array K} (hfill : FillsTables acc L.tableLogHeights fill) {chunk : Nat} (hchunk : 0 < chunk)
    {w : StackWitness} (hw : build chunk fill r (StackLayout.ofLayout L) = some w) {i : Nat}
    (hi : i < w.q.size - placedTotal (kappasOf L)) :
    (0 : BitVec 64) = kWord (w.q.getD (placedTotal (kappasOf L) + i) 0) := by
  obtain ⟨hκ, -, -, -, hpl, hlog, -, -, -⟩ := layout_facts hL
  subst hκ
  have hs := (build_columns hL hmem hbc hr hfill hchunk hw).2
  have hz := (stackArray_colsOf acc L hpl hlog hmem hbc img).2.2 (placedTotal (kappasOf L) + i) (by omega)
  rw [hs, Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by omega)] at hz
  rw [Array.getD_eq_getD_getElem?, hz]
  rfl

#guard_axioms padTail_dispatch
#guard_axioms padTail_end
#guard_axioms padTail_value

end

end ProverAsm.Layout.X64.Build.Jobs.PadTail
