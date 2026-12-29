module

public import ProverAsm.Layout.X64.Build.Jobs.Counters.Trampoline
public import ProverAsm.Layout.X64.Build.Jobs.WordsEff
public import ProverAsm.Runtime.Sites.WitnessBuild

/-!
# The bytecode counters' dispatch from the pool's one contract (x86-64)

`layout::build` fills `BYTECODE_FINAL_COUNTERS` by `parallel::fill` (`countersJob`, the drain at `2507`): slot `i` of
the `n` slots at `base` gets `gpow[bytecode_count[i]]`, in chunks of `w`.

- `countersInv_of_mapped`: `CountersInv` needs only the bytes that the trampoline reads, and the job's bytes mapped;
- `counters_dispatch`: the dispatch under `DrainSpecMachine`, from the trampoline's confined walk (`counters_run`), from
  the opening of the dispatch to the end of the site's wait;
- `counters_end`: memory after it: every slot is the word of `gpow[bytecode_count[i]]`, every other byte as it was, but
  for the bytes that `drain` leaves unstated;
- `counters_end_model`: with `gpow` and `bytecode_count` the run's (`gPowers r.span`, `r.bytecodeCount`) and `n` the
bytecode's padded length, that word is word `i` of `BYTECODE_FINAL_COUNTERS` in `build`'s `Witness::columns`.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.Counters

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Witness.Closure5Closure3Closure0 (code)
open ProverAsm.Model.Witness.Columns LeanVM LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

public section

/-! ## The invariant -/

section
variable {y : CountersEnv} {w n : Nat} {gpow : Array K} {bc : Array Nat} {d d' : DataMem}

/-- **The counters' invariant needs only what the trampoline reads, and the job's bytes mapped.** -/
theorem countersInv_of_mapped (h : CountersInv y w n gpow bc d) (hag : ∀ q, InRegions (countersReads y gpow bc) q →
    d'.get? q = d.get? q)
    (hm : ∀ q, CountersJ y n gpow bc q → (d'.get? q).isSome) : CountersInv y w n gpow bc d' := by
  have hout := inv_out h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨hcb, hcw, hcn, hcv⟩, hw0,
    ⟨gcap, hgc, hgp, hgs, hgle, hg63, hg0, hg8⟩, ⟨hksw, hksb⟩,
    ⟨bcap, hbc, hbp, hbl, hble, hb63, hb0, hb8⟩, hu32, -⟩ := h
  have mem : ∀ i, (hi : i < (countersReads y gpow bc).length) → (countersReads y gpow bc)[i] ∈ countersReads y gpow
      bc :=
    fun i hi ↦ List.getElem_mem hi
  have md : (y.data, 8) ∈ countersReads y gpow bc := mem 0 (by simp [countersReads])
  have me : (y.e, 16) ∈ countersReads y gpow bc := mem 1 (by simp [countersReads])
  have me0 : (y.e0, 8) ∈ countersReads y gpow bc := mem 2 (by simp [countersReads])
  have mf : (y.f, 16) ∈ countersReads y gpow bc := mem 3 (by simp [countersReads])
  have mg : (y.g, 8) ∈ countersReads y gpow bc := mem 4 (by simp [countersReads])
  have mh : (y.h, 8) ∈ countersReads y gpow bc := mem 5 (by simp [countersReads])
  have mk : (y.k, 16) ∈ countersReads y gpow bc := mem 6 (by simp [countersReads])
  have mv : (y.v, 24) ∈ countersReads y gpow bc := mem 7 (by simp [countersReads])
  have mgp : (y.gp, 24) ∈ countersReads y gpow bc := mem 8 (by simp [countersReads])
  have mgb : (y.gb, 8 * gpow.size) ∈ countersReads y gpow bc := mem 9 (by simp [countersReads])
  have mtr : (off y.tr 192, 24) ∈ countersReads y gpow bc := mem 10 (by simp [countersReads])
  have mbb : (y.bb, 4 * bc.size) ∈ countersReads y gpow bc := mem 11 (by simp [countersReads])
  have W0 {a N L v} := reads_word0 (a := a) (N := N) (L := L) (v := v) hout.2.2.2 hag
  have W {a N o L v} := reads_word (a := a) (N := N) (o := o) (L := L) (v := v) hout.2.2.2 hag
  have U0 {a N v} := reads_usize0 (a := a) (N := N) (v := v) hout.2.2.2 hag
  have U {a N o v} := reads_usize (a := a) (N := N) (o := o) (v := v) hout.2.2.2 hag
  refine ⟨W0 md (by decide) h0, W0 me (by decide) h1, W me (o := 8) (by decide) h2, W0 me0 (by decide) h3,
    W0 mf (by decide) h4, W mf (o := 8) (by decide) h5, W0 mh (by decide) h6, W0 mg (by decide) h7,
    W0 mk (by decide) h8, W mk (o := 8) (by decide) h9,
    ⟨W0 mv (by decide) hcb, W mv (o := 8) (by decide) hcw, W mv (o := 16) (by decide) hcn, hcv⟩,
    hw0, ⟨gcap, U0 mgp (by decide) hgc, U mgp (o := 8) (by decide) hgp, U mgp (o := 16) (by decide) hgs, hgle, hg63,
        hg0, hg8⟩,
    ⟨hksw, fun i hi ↦ ?_⟩,
    ⟨bcap, U0 mtr (by decide) hbc, U mtr (o := 8) (by decide) hbp, U mtr (o := 16) (by decide) hbl, hble, hb63, hb0,
        hb8⟩,
    fun i hi ↦ W mbb (o := 4 * i) (by omega) (hu32 i hi), fun c hc ↦ ⟨fun i hi ↦ hm _ ?_, (hout.1 c hc).2⟩, hout.2⟩
  · rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, Array.length_toList] at hi
    rw [← hksb i (by rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, Array.length_toList]; exact hi)]
    have := reads_bytes hout.2.2.2 hag mgb (o := 0) (L := 8 * gpow.size) (by omega) i hi
    rwa [BitVec.add_zero] at this
  · obtain rfl := List.mem_singleton.1 hc
    have := (hout.1 y.base hc).2
    unfold NoWrap at this
    exact ⟨_, List.mem_cons_self, ProverAsm.Runtime.inRange_ofNat hi (by omega)⟩

end

/-! ## The dispatch -/

/-- **The bytecode counters' dispatch from the pool's one contract**, from the opening of the dispatch to the end of the
site's wait: the claims never stop (`CountersBound`): the site is at `out`, the wait over, and memory is as `DrainEnd`
says. -/
theorem counters_dispatch [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S T off : Nat}
    {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) (hS : 48 ≤ S) {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 ×
    Nat}
    {y : CountersEnv} {vt : BitVec 64} {w n : Nat} {gpow : Array K} {bc : Array Nat} {o : MachineState}
    {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} (hb : CountersBound n gpow bc)
    (hA : DispatchAt rt S T tbs off (countersJob y.data vt w n) cell σ lines wp o m slot priv out J₀ I stop)
    (hinv : CountersInv y w n gpow bc m.dmem)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (countersJob y.data vt w n) cell σ lines 0 m slot priv stop stk mem)
    (CountersJ y n gpow bc)
      (fun _ ↦ InRegions (countersReads y gpow bc)) (wordsW [y.base] w n)) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (countersJob y.data vt w n) 0 (wordsEff [y.base] w n (cval gpow bc))
          (LateFree σ wp T tbs) rt σ tbs off
        lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have hout := inv_out hinv
  refine words_dispatch hd hA (counters_run hp rt hS y vt w n gpow bc cell hb stop) (fun c hc ↦ (hout.1 c hc).2)
      hout.2.1
    (fun q ⟨c, hc, hq⟩ ↦ ?_) (fun q hq ↦ .inl ⟨countersJ_of_reads hq, fun ⟨c, hc, hin⟩ ↦
      hout.2.2.1 q ⟨_, List.mem_map_of_mem hc, hin⟩ hq⟩) hJ fun _ ↦ countersInv_of_mapped hinv
  obtain rfl := List.mem_singleton.1 hc
  exact ⟨_, List.mem_cons_self, hq⟩

/-! ## The end -/

/-- **Memory after the dispatch**: every slot `i < n` of the column is `gpow[bytecode_count[i]]`'s word, every other
byte is as at `drain`'s call, but for `drain`'s stack, the pool's counts, `Free` and the runtime's memory. -/
theorem counters_end [Kraken.Labels] {rt : Runtime} {S T off : Nat} {y : CountersEnv} {vt : BitVec 64} {w n : Nat}
    {gpow : Array K}
    {bc : Array Nat} {Free : BitVec 64 → Prop} {σ σ' : RtState} {tbs : Nat → BitVec 64} {lines lines' : Nat → BitVec 64
    × Nat}
    {m m' : MachineData} (hinv : CountersInv y w n gpow bc m.dmem)
    (h : DrainEnd S T (countersJob y.data vt w n) 0 (wordsEff [y.base] w n (cval gpow bc)) Free rt σ tbs off lines m m'
    σ' lines') :
    (∀ i < n, (∀ j < 8, ¬ WordsHole S T σ lines Free m (y.base + BitVec.ofNat 64 (8 * i + j))) →
      WordAt m'.dmem (y.base + BitVec.ofNat 64 (8 * i)) 8 (kWord (gpow.getD (bc.getD i 0) 0)).toNat) ∧
    ∀ q, ¬ WordsHole S T σ lines Free m q → ¬ InRange y.base (8 * n) q → m'.dmem.get? q = m.dmem.get? q := by
  have hout := inv_out hinv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hw0, -⟩ := hinv
  have he := words_end (fun c hc ↦ (hout.1 c hc).2) hout.2.1 h
  rw [show (countersJob y.data vt w n).tasks = (n + w - 1) / w from rfl] at he
  obtain ⟨h1, h2⟩ := he
  rw [min_tasks_mul hw0] at h1 h2
  exact ⟨fun i hi hh ↦ h1 0 (by simp) i hi hh, fun q hq hn ↦ h2 q hq fun ⟨c, hc, hin⟩ ↦
      hn (List.mem_singleton.1 hc ▸ hin)⟩

/-! ## The model's column -/

/-- **The run's counts are in bounds**: `gpow` has the powers below the run's `span`, which is at least `counts`, and
each count is below `counts`. -/
theorem countersBound_of_run {r : Run} {n : Nat} (hn : n ≤ r.bytecodeCount.size)
    (h : ∀ i (h : i < r.bytecodeCount.size), r.bytecodeCount[i] < r.counts) : CountersBound n (gPowers r.span)
    r.bytecodeCount :=
  ⟨hn, fun i hi _ ↦ by
    rw [gPowers, Array.size_ofFn]
    exact Nat.lt_of_lt_of_le (h i hi) (Nat.le_max_right _ _)⟩

/-- `gpow[bytecode_count[i]]`, the run's, is word `i` of `BYTECODE_FINAL_COUNTERS` in `build`'s
`Witness::columns`. -/
theorem counters_value {κ : Nat} {img : MemoryImage κ}
    {acc : Rows} {bytecode : List K} {L : Protocol.Verifier.Layout}
    (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    {r : Run} (hr : RunAgrees img acc r)
    {fill : Nat → Nat → Array K} (hfill : FillsTables acc L.tableLogHeights fill)
    {chunk : Nat} (hchunk : 0 < chunk) {wit : StackWitness}
    (hw : build chunk fill r (StackLayout.ofLayout L) =
      some wit) {i : Nat} (hi : i < 2 ^ L.logBytecode) :
    (gPowers r.span).getD (r.bytecodeCount.getD i 0) 0 =
      ((wit.columns (StackLayout.ofLayout L)).getD 4 #[]).getD i 0 := by
  let rc := recommendedChunkSize 1 (2 ^ L.logBytecode)
  have hrc : 0 < rc := recommendedChunkSize_pos _ _
  have hN : 0 < (2 ^ L.logBytecode + rc - 1) / rc :=
      Nat.div_pos (by have := Nat.one_le_two_pow (n := L.logBytecode); omega) hrc
  have ht : Tiles 1 0 ((2 ^ L.logBytecode + rc - 1) / rc) [⟨0, (2 ^ L.logBytecode + rc - 1) / rc, 0⟩] :=
    ⟨rfl, hN, le_rfl, Nat.one_pos, le_rfl⟩
  let g : Nat → K → K := fun i _ ↦ (gPowers r.span).getD (r.bytecodeCount.getD i 0) 0
  have h1 := congrFun (chunks_deterministic hrc g ht (.refl _) (fun _ ↦ 0)) i
  have h2 := congrFun (bytecodeCounters_deterministic (threads := 1) hL hmem hbc hr hfill hchunk hw ht (.refl _)
    (fun _ ↦ 0)) i
  rw [h1, ite_eq_left hi] at h2
  rw [ite_eq_left hi] at h2
  exact h2

/-- **The column is the model's**: with `gpow` and `bytecode_count` the run's and `n` the bytecode's padded length `2 ^
logBytecode`, slot `i < n` of the column after the dispatch holds word `i` of `BYTECODE_FINAL_COUNTERS` in `build`'s
`Witness::columns`, when its bytes are off what the dispatch leaves unstated. -/
theorem counters_end_model [Kraken.Labels] {κ : Nat} {img : MemoryImage κ}
    {acc : Rows} {bytecode : List K} {L : Protocol.Verifier.Layout}
    (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    {r : Run} (hr : RunAgrees img acc r)
    {fill : Nat → Nat → Array K} (hfill : FillsTables acc L.tableLogHeights fill)
    {chunk : Nat} (hchunk : 0 < chunk) {wit : StackWitness}
    (hw : build chunk fill r (StackLayout.ofLayout L) = some wit)
    {rt : Runtime} {S T off w : Nat} {y : CountersEnv} {vt : BitVec 64} {Free : BitVec 64 → Prop} {σ σ' : RtState}
    {tbs : Nat → BitVec 64} {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (hinv : CountersInv y w (2 ^ L.logBytecode) (gPowers r.span) r.bytecodeCount m.dmem)
    (h : DrainEnd S T (countersJob y.data vt w (2 ^ L.logBytecode)) 0
      (wordsEff [y.base] w (2 ^ L.logBytecode) (cval (gPowers r.span) r.bytecodeCount)) Free rt σ tbs off lines m m' σ'
          lines')
    {i : Nat} (hi : i < 2 ^ L.logBytecode)
    (hh : ∀ j < 8, ¬ WordsHole S T σ lines Free m (y.base + BitVec.ofNat 64 (8 * i + j))) :
    WordAt m'.dmem (y.base + BitVec.ofNat 64 (8 * i)) 8
      (kWord (((wit.columns (StackLayout.ofLayout L)).getD 4 #[]).getD i 0)).toNat := by
  rw [← counters_value hL hmem hbc hr hfill hchunk hw hi]
  exact (counters_end hinv h).1 i hi hh

#guard_axioms counters_dispatch
#guard_axioms counters_end
#guard_axioms counters_end_model

end

end ProverAsm.Layout.X64.Build.Jobs.Counters
