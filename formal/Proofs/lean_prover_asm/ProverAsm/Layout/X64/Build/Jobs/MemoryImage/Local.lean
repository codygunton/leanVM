module

public import ProverAsm.Contract.Commit.Layout
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Run
public import ProverAsm.Runtime.Sites.WitnessBuild

/-!
# The memory image's dispatch from the pool's one contract (x86-64)

`layout::build`'s memory image (`parallel::for_each_chunk(cells / 1024, …)`, directive `2231`): word `i` of column `c`
is the model's value of cell `i` (`memVal`, `cellValues` through the cell's page).

- `memoryImageInv_of_mapped`: `MemoryImageInv` needs only the bytes that the closure reads, and the job's bytes
  mapped;
- `memoryImage_dispatch`: the dispatch under `DrainSpecMachine`, from the closure's confined walk (`memoryImage_run`),
from the opening of the dispatch to the end of the site's wait;
- `memoryImage_end`: memory after it: the columns' words are the model's, every other byte as it was, but for the bytes
  that `drain` leaves unstated;
- `memoryImage_value`: on `build`'s branch, those words are the four image columns of `build`'s `Witness::columns`
  (`cellValues_eq`, `build_columns`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.Closure5Closure2 (code)
open ProverAsm.Model.Witness.Columns LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64

public section

/-! ## The invariant -/

/-- **The memory image's invariant needs only what the closure reads, and the job's bytes mapped.** -/
theorem memoryImageInv_of_mapped [Kraken.Labels] {y : MemoryImageEnv} {mem : Memory} {gpow : Array K} {cells : Nat}
    {d d' : DataMem} (h : MemoryImageInv y mem gpow cells d) (hag : ∀ q, InRegions (memoryImageReads y mem gpow) q →
    d'.get? q = d.get? q)
    (hm : ∀ q, MemoryImageJ y mem gpow cells q → (d'.get? q).isSome) : MemoryImageInv y mem gpow cells d' := by
  obtain ⟨h0, h1, h2, h3, hpl, hq0, hq8, hlen, hcp, hcells, hvec, hks, hunw, hco⟩ := h
  obtain ⟨hcm, hpw, hra, hrw⟩ := hco
  have rData : (y.data, 32) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rPl : (y.pl, 1) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rQ : (y.q, 16) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rCp : (y.cp, 32) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rX : (y.x, 32) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rPb : (y.pb, 8 * mem.pages.size) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rGp : (y.gp, 24) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rGb : (y.gb, 8 * gpow.size) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rUnw : (addrOf unwrittenCellLabel, 32) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rPage : ∀ p < mem.pages.size, (y.pages p, 32 * 2 ^ pageLog) ∈ memoryImageReads y mem gpow :=
    fun p hp ↦ List.mem_append_right _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)
  have W0 {a N L v} := reads_word0 (a := a) (N := N) (L := L) (v := v) hrw hag
  have W {a N o L v} := reads_word (a := a) (N := N) (o := o) (L := L) (v := v) hrw hag
  have U0 {a N v} := reads_usize0 (a := a) (N := N) (v := v) hrw hag
  have U {a N o v} := reads_usize (a := a) (N := N) (o := o) (v := v) hrw hag
  have B {a : BitVec 64} {N : Nat} {bs : List UInt8} (ha : (a, N) ∈ memoryImageReads y mem gpow) (hn : bs.length ≤ N)
      (h : BytesAt d a bs) : BytesAt d' a bs := fun i hi ↦ by
    have := reads_bytes hrw hag ha (o := 0) (L := bs.length) (by omega) i hi
    rw [BitVec.add_zero] at this
    exact this.trans (h i hi)
  have V {a ptr : BitVec 64} {N len : Nat} (ha : (a, N) ∈ memoryImageReads y mem gpow) (hn : 24 ≤ N)
      (h : VecAt d a ptr len) :
      VecAt d' a ptr len := by
    obtain ⟨cap, hc, hp, hl, h4⟩ := h
    exact ⟨cap, U0 ha (by omega) hc, U ha (by omega) hp, U ha (by omega) hl, h4⟩
  obtain ⟨hxw, hml, hmv, hbw, hpg⟩ := hcells
  have hcells' : CellsAt d' y.x mem y.pages y.pb := by
    refine ⟨hxw, U rX (by decide) hml, V rX (by decide) hmv, hbw, fun p hp ↦ ?_⟩
    obtain ⟨hsz, hpa, hp0, hpn, hcl⟩ := hpg p hp
    refine ⟨hsz, U rPb (by omega) hpa, hp0, hpn, fun i hi ↦ ?_⟩
    obtain ⟨hb, hc⟩ := hcl i hi
    have hlen : (mem.pages[p].getD i Cell.unwritten).word.toBytes.length = 24 := by
      simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    refine ⟨fun j hj ↦ ?_, ProverAsm.Runtime.WordAt.of_agree hc fun j hj ↦ ?_⟩
    · exact (reads_bytes hrw hag (rPage p hp) (o := 32 * i) (L := 32) (by simp only [pageLog]; omega) j (by
        omega)).trans (hb j hj)
    · have := reads_bytes hrw hag (rPage p hp) (o := 32 * i) (L := 32) (by simp only [pageLog]; omega) (24 + j) (by
        omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact ⟨W0 rData (by decide) h0, W rData (o := 8) (by decide) h1, W rData (o := 16) (by decide) h2, W rData (o := 24)
      (by decide) h3,
    W0 rPl (by decide) hpl, W0 rQ (by decide) hq0, W rQ (o := 8) (by decide) hq8, hlen,
    fun c hc ↦ W rCp (o := 8 * c) (by omega) (hcp c hc), hcells', V rGp (by decide) hvec,
    ⟨hks.1, B rGb (by rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, Array.length_toList]) hks.2⟩, B rUnw (by
        simp) hunw,
    ⟨fun c hc ↦ ⟨fun i hi ↦ hm _ ⟨(c, 8 * cells), List.mem_append_left _ (List.mem_map_of_mem hc),
      ProverAsm.Runtime.inRange_ofNat hi (by have := (hcm c hc).2; unfold NoWrap at this; omega)⟩, (hcm c hc).2⟩, hpw,
          hra, hrw⟩⟩

/-! ## The dispatch -/

/-- **The memory image's dispatch from the pool's one contract**, from the opening of the dispatch to the end of the
site's wait: the claims never stop (`CountsBound`): the site is at `out`, the wait over, and memory is as `DrainEnd`
says. -/
theorem memoryImage_dispatch [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S T off : Nat}
    {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) (hS : rt.budget + 480 ≤ S) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {y : MemoryImageEnv} {vt : BitVec 64} {mem : Memory} {gpow : Array K} {cells : Nat} {o : MachineState}
    {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} (hb : CountsBound mem gpow cells)
    (hpz : ∀ p < mem.pages.size, y.pages p ≠ 0)
    (hA : DispatchAt rt S T tbs off (memoryImageJob y.data vt cells) cell σ lines wp o m slot priv out J₀ I stop)
    (hinv : MemoryImageInv y mem gpow cells m.dmem)
    (hJ : ∀ stk mem', JobOk (dispOf rt S T tbs off (memoryImageJob y.data vt cells) cell σ lines 0 m slot priv stop stk
    mem')
      (MemoryImageJ y mem gpow cells) (fun _ q ↦ InRegions (memoryImageReads y mem gpow) q ∨ CallGot q)
          (wordsW y.cols 1024 cells)) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (memoryImageJob y.data vt cells) 0 (wordsEff y.cols 1024 cells (memVal mem gpow))
          (LateFree σ wp T tbs) rt σ tbs
        off lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hout⟩ := id hinv
  have hcJ : ∀ q, InColumns y.cols cells q → MemoryImageJ y mem gpow cells q := fun q ⟨c, hc, hq⟩ ↦
    ⟨(c, 8 * cells), List.mem_append_left _ (List.mem_map_of_mem hc), hq⟩
  refine words_dispatch hd hA (memoryImage_run hp rt hS y vt mem gpow cells cell hb hpz
    (fun q hq ↦ ((hJ (fun _ ↦ 0) m.dmem).off q (hcJ q hq)).2.2.2.2.1) stop) (fun c hc ↦ (hout.1 c hc).2) hout.2.1 hcJ
    (fun q hq ↦ hq.imp_left fun ⟨r, hr, hin⟩ ↦ ⟨⟨r, List.mem_append_right _ hr, hin⟩, fun ⟨c, hc, hin'⟩ ↦
      hout.2.2.1 q ⟨_, List.mem_map_of_mem hc, hin'⟩ ⟨r, hr, hin⟩⟩) hJ
    fun _ hag ↦ memoryImageInv_of_mapped hinv fun q hq ↦ hag q (.inl hq)

/-- **Memory after the dispatch**: word `i < 1024·⌊cells / 1024⌋` of column `c < 4` is the value `c` of cell `i`, every
byte off the columns is as at `drain`'s call, but for `drain`'s stack, the pool's counts, `Free` and the runtime's
memory. -/
theorem memoryImage_end [Kraken.Labels] {rt : Runtime} {S T off : Nat} {y : MemoryImageEnv} {vt : BitVec 64}
    {mem : Memory} {gpow : Array K}
    {cells : Nat} {Free : BitVec 64 → Prop} {σ σ' : RtState} {tbs : Nat → BitVec 64} {lines lines' : Nat → BitVec 64 ×
    Nat} {m m' : MachineData}
    (hinv : MemoryImageInv y mem gpow cells m.dmem) (hcells : 1024 ∣ cells)
    (h : DrainEnd S T (memoryImageJob y.data vt cells) 0 (wordsEff y.cols 1024 cells (memVal mem gpow)) Free rt σ tbs
    off lines m m' σ' lines') :
    (∀ c < 4, ∀ i < cells, (∀ j < 8, ¬ WordsHole S T σ lines Free m (y.cols.getD c 0 + BitVec.ofNat 64 (8 * i + j))) →
      WordAt m'.dmem (y.cols.getD c 0 + BitVec.ofNat 64 (8 * i)) 8 (memVal mem gpow c i).toNat) ∧
    ∀ q, ¬ WordsHole S T σ lines Free m q → ¬ InColumns y.cols cells q → m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨-, -, -, -, -, -, -, hlen, -, -, -, -, -, hout⟩ := hinv
  obtain ⟨h1, h2⟩ := words_end (fun c hc ↦ (hout.1 c hc).2) hout.2.1 h
  rw [show (memoryImageJob y.data vt cells).tasks = cells / 1024 from rfl, Nat.div_mul_cancel hcells,
      Nat.min_self] at h1 h2
  exact ⟨fun c hc i hi hh ↦ h1 c (by omega) i hi hh, h2⟩

/-- **The counts' bound from the run's**: `build`'s `gpow` has `r.span` powers, and each cell's count is below `span`
(`CountsBelowSpan`). -/
theorem countsBound_of_run {r : Run} {cells : Nat} (hn : cells ≤ r.mem.len) (h : ∀ i < r.mem.len, (r.mem.cell i).count <
    r.span) :
    CountsBound r.mem (gPowers r.span) cells := fun i hi ↦ by
  rw [gPowers, Array.size_ofFn]
  exact h i (Nat.lt_of_lt_of_le hi hn)

/-- **The memory image is the model's**: with `build`'s run `r` (`RunAgrees`) at `2 ^ κ` cells, word `i` of image
column `c < 4` written by the dispatch (`memoryImage_end`) is word `i` of column `c` of `build`'s `Witness::columns`.
-/
theorem memoryImage_value {κ : Nat} {img : MemoryImage κ} {acc : Rows} {bytecode : List K}
    {L : Protocol.Verifier.Layout} (hL : buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hmem : acc.mem.size = 2 ^ κ) (hbc : acc.bc.size = 2 ^ L.logBytecode) {r : Run} (hr : RunAgrees img acc r)
    {fill : Nat → Nat → Array K} (hfill : FillsTables acc L.tableLogHeights fill) {chunk : Nat} (hchunk : 0 < chunk)
    {w : StackWitness} (hw : build chunk fill r (StackLayout.ofLayout L) = some w) {i c : Nat} (hi : i < 2 ^ κ)
    (hc : c < 4) :
    memVal r.mem (gPowers r.span) c i = kWord (((w.columns (StackLayout.ofLayout L)).getD c #[]).getD i 0) := by
  rw [(build_columns hL hmem hbc hr hfill hchunk hw).1, ← cellValues_eq img acc r hr _ hi hc]
  unfold memVal memValue
  simp [Vector.getElem_toArray, Array.getD_eq_getD_getElem?, hc]

#guard_axioms memoryImage_dispatch
#guard_axioms memoryImage_end
#guard_axioms countsBound_of_run
#guard_axioms memoryImage_value

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
