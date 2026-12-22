module

public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Runtime.Sites.WitnessBuild
public import ProverAsm.Bus.X64.Coarsen.Kit
public import ProverAsm.Contract.Commit.Layout

/-!
# The bytecode counters' dispatch on the machine

`layout::build` fills `BYTECODE_FINAL_COUNTERS` by `parallel::fill` (`countersJob`, the drain at
`2507`): slot `i` of the `n` slots at `base` gets `gpow[bytecode_count[i]]`, in chunks of `w`.

- `counters_invFrame`: `CountersInv` reads no byte of the column: every byte it reads lies in
  `countersReads`, which `ColumnsOut` puts apart from the column;
- `counters_site`: under `DrainSpecRaceFree` and the trampoline's contract
  (`BytecodeCountersJobSpec`), `drain` leaves every slot `i < n` of the column the word of
  `gpow[bytecode_count[i]]`, every other byte as it was outside `DrainFrame` (`WordsPost`, from
  `wordsEff_site`);
- `counters_site_model`: with `gpow` and `bytecode_count` the run's (`gPowers r.span`,
  `r.bytecodeCount`) and `n` the bytecode's padded length, that word is word `i` of
  `BYTECODE_FINAL_COUNTERS` in `build`'s `Witness::columns` (`bytecodeCounters_deterministic`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Columns LeanVM LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

public section

/-! ## The invariant's frame -/

section
variable {y : CountersEnv} {w n : Nat} {gpow : Array K} {bc : Array Nat}

/-- The invariant's last fact: the column, apart from what the trampoline reads. -/
theorem counters_out {d : DataMem} (h : CountersInv y w n gpow bc d) :
    ColumnsOut d [y.base] n (countersReads y gpow bc) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

/-- Bytes of a read region at offset `o`, apart from the column, keep their values. -/
private theorem agree_of_reads {d d' : DataMem} (hout : ColumnsOut d [y.base] n (countersReads y gpow bc))
    (hs : SameOutside d d' (InColumns [y.base] n)) {a : BitVec 64} {N : Nat}
    (ha : (a, N) ∈ countersReads y gpow bc) {o L : Nat} (hL : o + L ≤ N) :
    ∀ i < L, d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
  hs _ fun ⟨c, hc, hin⟩ ↦ hout.2.2.1 _ ⟨(c, 8 * n), List.mem_map_of_mem hc, hin⟩
    ⟨_, ha, by
      have := hout.2.2.2 _ ha
      unfold NoWrap at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [InRange]
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have := a.isLt
      omega⟩

private theorem word_of_reads {d d' : DataMem} (hout : ColumnsOut d [y.base] n (countersReads y gpow bc))
    (hs : SameOutside d d' (InColumns [y.base] n)) {a : BitVec 64} {N : Nat}
    (ha : (a, N) ∈ countersReads y gpow bc) {o L v : Nat} (hL : o + L ≤ N)
    (h : WordAt d (a + BitVec.ofNat 64 o) L v) : WordAt d' (a + BitVec.ofNat 64 o) L v :=
  h.of_agree (agree_of_reads hout hs ha hL)

private theorem word0_of_reads {d d' : DataMem} (hout : ColumnsOut d [y.base] n (countersReads y gpow bc))
    (hs : SameOutside d d' (InColumns [y.base] n)) {a : BitVec 64} {N : Nat}
    (ha : (a, N) ∈ countersReads y gpow bc) {L v : Nat} (hL : L ≤ N) (h : WordAt d a L v) :
    WordAt d' a L v := by
  have := word_of_reads (o := 0) (L := L) (v := v) hout hs ha (by omega) (by rwa [BitVec.add_zero])
  rwa [BitVec.add_zero] at this

private theorem usize_of_reads {d d' : DataMem} (hout : ColumnsOut d [y.base] n (countersReads y gpow bc))
    (hs : SameOutside d d' (InColumns [y.base] n)) {a : BitVec 64} {N : Nat}
    (ha : (a, N) ∈ countersReads y gpow bc) {o v : Nat} (hL : o + 8 ≤ N) (h : UsizeAt d (off a o) v) :
    UsizeAt d' (off a o) v :=
  ProverAsm.Bus.X64.Coarsen.UsizeAt.of_eq h (agree_of_reads hout hs ha hL)

/-- **The invariant reads no byte of the column**: a change of memory confined to the column that
keeps mapped memory mapped keeps `CountersInv`. -/
theorem counters_invFrame {d d' : DataMem} (h : CountersInv y w n gpow bc d) (hk : Kept d d')
    (hs : SameOutside d d' (InColumns [y.base] n)) : CountersInv y w n gpow bc d' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨hcb, hcw, hcn, hcv⟩, hw0,
    ⟨gcap, hgc, hgp, hgs, hgle, hg63, hg0, hg8⟩, ⟨hksw, hksb⟩,
    ⟨bcap, hbc, hbp, hbl, hble, hb63, hb0, hb8⟩, hu32, hout⟩ := h
  have mem : ∀ i, (hi : i < (countersReads y gpow bc).length) → (countersReads y gpow bc)[i] ∈ countersReads y gpow bc :=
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
  have W0 := fun {a N L v} (ha : (a, N) ∈ countersReads y gpow bc) (hL : L ≤ N) (h : WordAt d a L v) ↦
    word0_of_reads hout hs ha hL h
  have W8 := fun {a N v} (ha : (a, N) ∈ countersReads y gpow bc) (hL : 8 + 8 ≤ N)
    (h : WordAt d (a + 8#64) 8 v) ↦ word_of_reads (o := 8) hout hs ha hL h
  refine ⟨W0 md (by decide) h0, W0 me (by decide) h1, W8 me (by decide) h2, W0 me0 (by decide) h3,
    W0 mf (by decide) h4, W8 mf (by decide) h5, W0 mh (by decide) h6, W0 mg (by decide) h7,
    W0 mk (by decide) h8, W8 mk (by decide) h9,
    ⟨W0 mv (by decide) hcb, W8 mv (by decide) hcw, word_of_reads (o := 16) hout hs mv (by decide) hcn, hcv⟩,
    hw0, ⟨gcap, ?_, usize_of_reads hout hs mgp (o := 8) (by decide) hgp,
      usize_of_reads hout hs mgp (o := 16) (by decide) hgs, hgle, hg63, hg0, hg8⟩,
    ⟨hksw, fun i hi ↦ ?_⟩,
    ⟨bcap, ?_, by rw [off]; exact usize_of_reads hout hs mtr (o := 8) (by decide) (by rw [off] at hbp; exact hbp),
      by rw [off]; exact usize_of_reads hout hs mtr (o := 16) (by decide) (by rw [off] at hbl; exact hbl),
      hble, hb63, hb0, hb8⟩,
    fun i hi ↦ ?_, ?_⟩
  · have := usize_of_reads hout hs mgp (o := 0) (by decide) (by rwa [off, BitVec.add_zero])
    rwa [off, BitVec.add_zero] at this
  · rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, Array.length_toList] at hi
    rw [← hksb i (by rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, Array.length_toList]; exact hi)]
    have := agree_of_reads (o := 0) hout hs mgb (L := 8 * gpow.size) (by omega) i hi
    rwa [BitVec.add_zero] at this
  · have := usize_of_reads hout hs mtr (o := 0) (by decide) (by rwa [off, BitVec.add_zero])
    rwa [off, BitVec.add_zero] at this
  · exact word_of_reads hout hs mbb (o := 4 * i) (by omega) (hu32 i hi)
  · exact ⟨fun c hc ↦ ⟨fun i hi ↦ hk _ ((hout.1 c hc).1 i hi), (hout.1 c hc).2⟩, hout.2⟩

end

/-! ## The site -/

/-- **The bytecode counters' dispatch**: under the pool's contract for race-free jobs and the
trampoline's contract, `drain`, entered with the job published, the counter at `0`, the job's
invariant, the runtime's state and the workers' scratches in place, the job's bytes and its stack
off them (`OffRt`), and its stack apart from the job's bytes, leaves slot `i < n` of the column the
word of `gpow[bytecode_count[i]]` (`WordsPost`); `WORKER_ID` (at `cell`) is not in the column. -/
theorem counters_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) (hjob : BytecodeCountersJobSpec rt S off cell)
    {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {T w0 : Nat}
    {y : CountersEnv} {vt : BitVec 64} {w n : Nat} {gpow : Array K} {bc : Array Nat}
    (hcell : ∀ i < 8, ¬ InRange y.base (8 * n) (cell + BitVec.ofNat 64 i)) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (countersJob y.data vt w n) cell 0 w0 m ∧
        CountersInv y w n gpow bc m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, CountersJ y n gpow bc p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ CountersJ y n gpow bc p)
      (WordsPost [y.base] w n ((n + w - 1) / w) (fun _ i ↦ kWord (gpow.getD (bc.getD i 0) 0)) S σ T lines) := by
  intro m hP
  have hnw : ∀ c ∈ [y.base], NoWrap c (8 * n) := fun c hc ↦ ((counters_out hP.2.1).1 c hc).2
  exact wordsEff_site hd _ hnw (by simp) (fun c hc i hi ↦ by rw [List.mem_singleton.mp hc]; exact hcell i hi)
    (fun d d' h hk hs ↦ counters_invFrame h hk hs) (hjob T tbs y vt w n gpow bc _) m hP

/-- `min (⌈n / w⌉ · w) n` is `n`. -/
theorem min_tasks_mul {n w : Nat} (hw : 0 < w) : min ((n + w - 1) / w * w) n = n := by
  have h1 := Nat.div_add_mod (n + w - 1) w
  have h2 := Nat.mod_lt (n + w - 1) hw
  rw [Nat.mul_comm] at h1
  omega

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
  have hN : 0 < (2 ^ L.logBytecode + rc - 1) / rc := Nat.div_pos (by have := Nat.one_le_two_pow (n := L.logBytecode); omega) hrc
  have ht : Tiles 1 0 ((2 ^ L.logBytecode + rc - 1) / rc) [⟨0, (2 ^ L.logBytecode + rc - 1) / rc, 0⟩] :=
    ⟨rfl, hN, le_rfl, Nat.one_pos, le_rfl⟩
  let g : Nat → K → K := fun i _ ↦ (gPowers r.span).getD (r.bytecodeCount.getD i 0) 0
  have h1 := congrFun (chunks_deterministic hrc g ht (.refl _) (fun _ ↦ 0)) i
  have h2 := congrFun (bytecodeCounters_deterministic (threads := 1) hL hmem hbc hr hfill hchunk hw ht (.refl _)
    (fun _ ↦ 0)) i
  rw [h1, ite_eq_left hi] at h2
  rw [ite_eq_left hi] at h2
  exact h2

/-- **The column is the model's**: with `gpow` and `bytecode_count` the run's and `n` the
bytecode's padded length `2 ^ logBytecode`, slot `i < n` of the column after the dispatch
(`WordsPost`, `counters_site`) holds word `i` of `BYTECODE_FINAL_COUNTERS` in `build`'s
`Witness::columns`, when its bytes lie outside `DrainFrame`. -/
theorem counters_site_model {κ : Nat} {img : MemoryImage κ}
    {acc : Rows} {bytecode : List K} {L : Protocol.Verifier.Layout}
    (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode)
    {r : Run} (hr : RunAgrees img acc r)
    {fill : Nat → Nat → Array K} (hfill : FillsTables acc L.tableLogHeights fill)
    {chunk : Nat} (hchunk : 0 < chunk) {wit : StackWitness}
    (hw : build chunk fill r (StackLayout.ofLayout L) =
      some wit)
    {base : BitVec 64} {w S T : Nat} (hw0 : 0 < w) {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {m m' : MachineData}
    (h : WordsPost [base] w (2 ^ L.logBytecode) ((2 ^ L.logBytecode + w - 1) / w)
      (fun _ i ↦ kWord ((gPowers r.span).getD (r.bytecodeCount.getD i 0) 0))
      S σ T lines m m')
    {i : Nat} (hi : i < 2 ^ L.logBytecode)
    (hf : ∀ j < 8, ¬ DrainFrame S σ T lines m (base + BitVec.ofNat 64 (8 * i + j))) :
    WordAt m'.dmem (base + BitVec.ofNat 64 (8 * i)) 8
      (kWord (((wit.columns (StackLayout.ofLayout L)).getD 4 #[]).getD i 0)).toNat := by
  rw [← counters_value hL hmem hbc hr hfill hchunk hw hi]
  exact h.1 0 (by simp) i (by rw [min_tasks_mul hw0]; exact hi) hf

end

end ProverAsm.Contract.Layout
