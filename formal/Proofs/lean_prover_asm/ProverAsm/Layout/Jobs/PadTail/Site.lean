module

public import ProverAsm.Heavy
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Runtime.Sites.WitnessBuild

/-!
# `split_stack`'s pad tail on the machine

`layout::build`'s pad tail (`chunks_mut(FILL_CHUNK)` zeroing the stack past the placed columns, directive `1107`)
publishes `padTailJob` and calls `drain`. Under the pool's contract and the trampoline's (`PadTailJobSpec`),
`padTail_site` gives `wordsEff_site`'s post: word `j < n` of the tail at `base` is `0`, every other byte outside
`DrainFrame` as it was. `padTail_site_model`: on `build`'s branch, those words are the tail's words of `build`'s
stack (`padTail_deterministic`'s argument, `build_columns`).

The invariant `PadTailInv` reads only `padTailReads`, apart from the tail, so it survives the claims' writes
(`padTail_invFrame`).
-/

namespace ProverAsm.Layout.Jobs.PadTail

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)

public section

/-- **The invariant reads no byte of the tail**: it survives a change of memory confined to the tail that keeps
mapped memory mapped. -/
theorem padTail_invFrame (data e v base : BitVec 64) (n : Nat) (d d' : DataMem)
    (h : PadTailInv data e v base n d) (hk : Kept d d') (hs : SameOutside d d' (InColumns [base] n)) :
    PadTailInv data e v base n d' := by
  obtain ⟨h0, h1, ⟨hb, hw, hn, hvw⟩, ⟨hcm, hpw, hra, hrw⟩⟩ := h
  -- A byte of a region the trampoline reads keeps its value.
  have hR : ∀ r ∈ padTailReads data e v, ∀ p, InRange r.1 r.2 p → d'.get? p = d.get? p := fun r hr p hp ↦
    hs p fun ⟨c, hc, hin⟩ ↦ by
      rw [List.mem_singleton.1 hc] at hin
      exact hra p ⟨_, List.mem_singleton_self _, hin⟩ ⟨r, hr, hp⟩
  have hword : ∀ {a : BitVec 64} {sz o x : Nat}, (a, sz) ∈ padTailReads data e v → o + 8 ≤ sz →
      WordAt d (a + BitVec.ofNat 64 o) 8 x → WordAt d' (a + BitVec.ofNat 64 o) 8 x := fun ha ho hx ↦
    hx.of_agree fun i hi ↦ hR _ ha _ (by
      have := hrw _ ha
      unfold NoWrap at this
      rw [InRange, BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, ← BitVec.ofNat_add,
        BitVec.toNat_ofNat]
      simp only
      omega)
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have rd : (data, 8) ∈ padTailReads data e v := by simp [padTailReads]
  have re : (e + 8#64, 8) ∈ padTailReads data e v := by simp [padTailReads]
  have rv : (v, 24) ∈ padTailReads data e v := by simp [padTailReads]
  have hword0 : ∀ {a : BitVec 64} {sz x : Nat}, (a, sz) ∈ padTailReads data e v → 8 ≤ sz →
      WordAt d a 8 x → WordAt d' a 8 x := fun ha ho hx ↦ by
    have := hword (o := 0) ha (by omega) (by rwa [z])
    rwa [z] at this
  refine ⟨hword0 rd (by omega) h0, hword0 re (by omega) h1,
    ⟨hword0 rv (by omega) hb, hword (o := 8) rv (by omega) hw,
      hword (o := 16) rv (by omega) hn, hvw⟩,
    ⟨fun c hc ↦ ⟨fun i hi ↦ hk _ ((hcm c hc).1 i hi), (hcm c hc).2⟩, hpw, hra, hrw⟩⟩

/-- **The pad tail's dispatch**: under the pool's contract for race-free jobs and the trampoline's
(`PadTailJobSpec`), `drain`, entered with the pad tail's job published, the counter at `0`, the invariant
(`PadTailInv`), the runtime's state and the workers' scratches in place, the job's bytes and its stack off them, and
its stack apart from the job's bytes, zeroes the tail's `n` words (`⌈n / FILL_CHUNK⌉` chunks), every other byte as it
was outside `DrainFrame` (`WordsPost`). The tail holds no byte of `WORKER_ID` (at `cell`). -/
theorem padTail_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) (hj : PadTailJobSpec rt S off cell) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {T w0 : Nat} {data vt e v base : BitVec 64} {n : Nat}
    (hcell : ∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i)) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (padTailJob data vt n) cell 0 w0 m ∧
        PadTailInv data e v base n m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, PadTailJ data e v base n p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ PadTailJ data e v base n p)
      (WordsPost [base] fillChunk n ((n + fillChunk - 1) / fillChunk) (fun _ _ ↦ 0) S σ T lines) := by
  intro m hP
  obtain ⟨-, -, -, hco⟩ := hP.2.1
  exact wordsEff_site hd (fun _ _ ↦ 0) (fun c hc ↦ (hco.1 c hc).2) hco.2.1
    (fun c hc ↦ by rw [List.mem_singleton.1 hc]; exact hcell) (padTail_invFrame data e v base n)
    (hj T tbs data vt e v base n (fun _ _ ↦ True)) m hP

/-- The `⌈n / FILL_CHUNK⌉` chunks cover the `n` words: `min (⌈n / w⌉ · w) n = n`. -/
theorem chunks_cover (n : Nat) : min ((n + fillChunk - 1) / fillChunk * fillChunk) n = n := by
  have hf : fillChunk = 65536 := rfl
  have h1 := Nat.div_add_mod (n + fillChunk - 1) fillChunk
  have h2 := Nat.mod_lt (n + fillChunk - 1) (show 0 < fillChunk by decide)
  rw [Nat.mul_comm]
  omega

/-- **The tail is the model's**: on `build`'s branch, word `i` of the tail past the placed columns, `0` in
`WordsPost`, is word `placedTotal + i` of `build`'s stack. -/
theorem padTail_site_model {κ : Nat} {img : MemoryImage κ} {acc : Rows} {bytecode : List K}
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

end

#guard_axioms padTail_site
#guard_axioms padTail_site_model

end ProverAsm.Layout.Jobs.PadTail
