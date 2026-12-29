module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Flat
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Base

/-!
# The blocks loop's invariant

Between two words of block `cj` (`H`, `W`, `K`), `w` words of the stacked bytecode consumed, the
map's nodes `ns` (`Flat.lean`) held by the function besides its blocks (`BlkG … (flatBlocks ns)`):

- `MapAt`: the map empty (root `0`, length `0`), or the nodes linked from the root at its height,
  each in memory, their entries the length;
- `PLoop cj w ns`: the blocks loop's facts (`BlkG`, the words left after the block, the block's
  end `hiW`), `w` between the block's start and end, ghost `74` its address, the map, at most one
  entry per word consumed.

`PH`, `PW`, `PK` are the cuts' facts; `InsertStep` is a key's insert, `K` to `H`. The facts carry
across a write on the stack (`ploop_stack`), and at the block's end they are `PColl`'s
(`pColl_of`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks RtIn.agree RtIn.stack blkG_congr)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-- The map at `root` of height `h` and length `len`: empty, or the nodes `ns` linked from the
root, each in memory, their entries `len`. -/
def MapAt (d : DataMem) (root : BitVec 64) (h len : Nat) (ns : List FNode) : Prop :=
  (root = 0 ∧ ns = [] ∧ len = 0) ∨ (Links ns root h ∧ (∀ n ∈ ns, n.At d) ∧ entries ns = len)

/-- Each entry's `Vec<u16>` of the nodes: at most `L` long, of capacity at most `2^15` (so a
`grow_one` does not overflow). -/
def VecsOk (ns : List FNode) (L : Nat) : Prop :=
  ∀ n ∈ ns, ∀ v ∈ n.vals, v.2.2.2 ≤ L ∧ v.2.1 ≤ 2 ^ 15

theorem VecsOk.mono {ns : List FNode} {L L' : Nat} (h : VecsOk ns L) (hL : L ≤ L') : VecsOk ns L' :=
  fun n hn v hv => ⟨(h n hn v hv).1.trans hL, (h n hn v hv).2⟩

/-- Block `cj`'s first word. -/
abbrev loW (cj : Nat) : Nat := 2 ^ 14 * cj

/-- Block `cj`'s end, of `n` instructions' stacked words. -/
abbrev hiW (n cj : Nat) : Nat := min (16 * n) (2 ^ 14 * (cj + 1))

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **The blocks loop's facts**, block `cj`, `w` words consumed, the map's nodes `ns`. -/
def PLoop (cj w : Nat) (ns : List FNode) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkG rt r cj (flatBlocks ns) g d ∧ cj < nBlk r.prog.length ∧
    g 67 = BitVec.ofNat 64 (16 * r.prog.length - 2 ^ 14 * (cj + 1)) ∧
    g 72 = g 31 + BitVec.ofNat 64 (8 * hiW r.prog.length cj) ∧
    loW cj ≤ w ∧ w ≤ hiW r.prog.length cj ∧ g 74 = g 31 + BitVec.ofNat 64 (8 * w) ∧
    MapAt d.dmem (g 69) (g 70).toNat (g 71).toNat ns ∧ (g 71).toNat ≤ w - loW cj ∧
    VecsOk ns (w - loW cj)

/-- **Between two words** (`H`), `w` consumed. -/
def PH (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns, PLoop rt r cj w ns g d

/-- **A word left** (`W`): word `w`, region `11`. -/
def PW (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns, PLoop rt r cj w ns g d ∧ w < hiW r.prog.length cj

/-- **A key** (`K`): the `w`th word consumed, nonzero; the map has room for it within the bound. -/
def PK (cj w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ns, PLoop rt r cj w ns g d ∧ loW cj < w ∧ (g 71).toNat + 1 ≤ w - loW cj ∧
    VecsOk ns (w - 1 - loW cj)

end

/-- **A key's insert**: from `K` to `H`, the same words consumed, or a stop entry. -/
def InsertStep [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ r : Run, r.Ok rt S → ∀ cj w, r.Reach S K (PK rt r cj w) fun st ↦ AtAllocFailure st ∨
    r.In S H (PH rt r cj w) st

/-! ## Across memory -/

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- The ghosts `BlkG` reads. -/
def blkGhosts : List Nat := [31, 36, 40, 60, 61, 62, 63, 64, 65, 66]

theorem blkG_ghosts {cj : Nat} {ex : List HeapBlock} {g g' : Nat → BitVec 64} {d : MachineData}
    (hg : ∀ j ∈ blkGhosts, g' j = g j) (h : BlkG rt r cj ex g d) : BlkG rt r cj ex g' d := by
  have e : ∀ j, j ∈ blkGhosts → g' j = g j := hg
  obtain ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, hrt⟩ := h
  rw [← e 31 (by decide)] at h31 hw hrt
  rw [← e 65 (by decide)] at hs hrt
  refine ⟨h1, h2, h3, h31, by rw [e 40 (by decide)]; exact h4, by rw [e 36 (by decide)]; exact h5,
    by rw [e 64 (by decide)]; exact h6, by rw [e 66 (by decide)]; exact h7, fun j hj => ?_, hw, hs, hrt⟩
  have : 60 + j ∈ blkGhosts := by
    simp only [blkGhosts, List.mem_cons, List.not_mem_nil]; omega
  rw [e _ this]
  exact h8 j hj

/-- `RtIn` holds of a permutation of the blocks. -/
theorem RtIn.perm {σ0 : RtState} {m0 d : MachineData} {nb nb' : List HeapBlock}
    (h : RtIn Tb rt σ0 m0 nb d) (hp : nb.Perm nb') : RtIn Tb rt σ0 m0 nb' d := by
  obtain ⟨hdf, σ, hrt, htab, hkl, hnl, ⟨hnd, how⟩, hnf, hnt, htf, hhk⟩ := h
  refine ⟨hdf, σ, hrt, htab, hkl, fun b hb hb0 => ?_, ⟨hp.nodup_iff.mp hnd, fun b hb => how b
    (hp.mem_iff.mpr hb)⟩, hnf, fun b hb => hnt b (hp.mem_iff.mpr hb), htf, hhk⟩
  rcases hnl b hb hb0 with h | h
  · exact .inl (hp.mem_iff.mp h)
  · exact .inr h

/-- `BlkG` holds of a permutation of the extra blocks. -/
theorem BlkG.perm {cj : Nat} {ex ex' : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (h : BlkG rt r cj ex g d) (hp : ex.Perm ex') : BlkG rt r cj ex' g d := by
  obtain ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, hrt⟩ := h
  exact ⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, RtIn.perm hrt ((hp.append_left _).cons _)⟩

end

/-- A node's memory, in memory that agrees on its block. -/
theorem FNode.At.congr {d d' : DataMem} {n : FNode} (h : n.At d) (ha : AgreeBlks [(n.a, n.size)] d d') :
    n.At d' := by
  have hb : ∀ t < n.size, d'.get? (n.a + BitVec.ofNat 64 t) = d.get? (n.a + BitVec.ofNat 64 t) :=
    ha _ (List.mem_singleton_self _)
  have hsz : 368 ≤ n.size := by unfold FNode.size; split <;> omega
  have hu : ∀ {o v}, o + 8 ≤ n.size → UsizeAt d (off n.a o) v → UsizeAt d' (off n.a o) v :=
    fun ho hu => Coll.usize_congr hu fun t ht => hb t (by omega)
  have hw : ∀ {o v}, o + 2 ≤ n.size → WordAt d (off n.a o) 2 v → WordAt d' (off n.a o) 2 v :=
    fun {o v} ho hw => ⟨fun i hi => by
      have := hw.1 i hi
      simp only [off] at this ⊢; rw [Repr.addr_add] at this ⊢; rwa [hb _ (by omega)],
      (wordOf_eq fun i hi => by simp only [off]; rw [Repr.addr_add]; exact hb _ (by omega)).trans hw.2⟩
  obtain ⟨h11, hlen, hpar, hpi, hvals, h0, hint⟩ := h
  refine ⟨h11, hw (by omega) hlen, ?_, fun hp => hw (by omega) (hpi hp), fun i hi => ?_, h0, fun hh => ?_⟩
  · have := hu (o := 0) (by omega) (by simpa [off] using hpar)
    simpa [off] using this
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hvals i hi
    exact ⟨hu (by omega) a1, hu (by omega) a2, hu (by omega) a3, hu (by omega) a4, a5, a6⟩
  · obtain ⟨hel, hed⟩ := hint hh
    have hs : n.size = 464 := by unfold FNode.size; simp only [show n.h ≠ 0 by omega, ↓reduceIte]
    refine ⟨hel, fun j hj => hu (by omega) (hed j hj)⟩

/-- The map, in memory that agrees on its nodes' blocks. -/
theorem MapAt.congr {d d' : DataMem} {root : BitVec 64} {h len : Nat} {ns : List FNode}
    (hm : MapAt d root h len ns) (ha : AgreeBlks (flatBlocks ns) d d') : MapAt d' root h len ns := by
  rcases hm with h0 | ⟨hl, hat, he⟩
  · exact .inl h0
  · refine .inr ⟨hl, fun n hn => (hat n hn).congr fun b hb => ?_, he⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact ha _ (List.mem_flatMap.mpr ⟨n, hn, List.mem_cons_self⟩)

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The loop's facts across a write on the call's stack.** -/
theorem ploop_stack (hr : r.Ok rt S) {cj w : Nat} {ns : List FNode} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : PLoop rt r cj w ns g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a) : PLoop rt r cj w ns g d' := by
  obtain ⟨hb, h1, h2, h3, h4, h5, h6, hm, h7, h8⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have ha := RtIn.agree hr.2 hrt hs hR
  refine ⟨blkG_congr hb ha (RtIn.stack hr.2 hrt hs hk hdf hR), h1, h2, h3, h4, h5, h6,
    hm.congr (ha.mono fun b hb => ?_), h7, h8⟩
  exact List.mem_cons_of_mem _ (List.mem_append_right _ hb)

end

/-! ## At the block's end -/

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- **At the block's end, `coll`'s facts**: the loop's facts at the block's end but the next word's
address. -/
theorem pColl_of {cj : Nat} {ns : List FNode} {g : Nat → BitVec 64} {d : MachineData}
    (hb : BlkG rt r cj (flatBlocks ns) g d) (hcj : cj < nBlk r.prog.length)
    (h67 : g 67 = BitVec.ofNat 64 (16 * r.prog.length - 2 ^ 14 * (cj + 1)))
    (h72 : g 72 = g 31 + BitVec.ofNat 64 (8 * hiW r.prog.length cj))
    (hm : MapAt d.dmem (g 69) (g 70).toNat (g 71).toNat ns)
    (hlen : (g 71).toNat ≤ hiW r.prog.length cj - loW cj) : PColl rt r cj g d := by
  have hlen' : (g 71).toNat ≤ 2 ^ 14 := by
    have : hiW r.prog.length cj - loW cj ≤ 2 ^ 14 := by
      simp only [hiW, loW]; omega
    omega
  rcases hm with ⟨h0, rfl, hl0⟩ | ⟨hl, hat, he⟩
  · refine ⟨none, hb, hcj, h67, h72, ⟨by rw [h0]; rfl, hl0⟩, hlen'⟩
  · obtain ⟨t, ht, hsh, hc, hp⟩ := treeAt_of_flat hl hat
    obtain ⟨x, hx, hxa, -, -⟩ := hl.hroot
    have hne : g 69 ≠ 0 := hxa ▸ hl.ne0 x hx
    refine ⟨some t, BlkG.perm hb hp.symm, hcj, h67, h72, ⟨by rw [ht], ?_, by rw [hc, he], hsh⟩, hlen'⟩
    intro h0
    exact hne (BitVec.eq_of_toNat_eq (by simpa using h0))

/-- The loop's facts, one more word consumed (a zero word, or a key not yet inserted), ghost `74`
the next word's address. -/
theorem ploop_next {cj w : Nat} {ns : List FNode} {g g' : Nat → BitVec 64} {d : MachineData}
    (h : PLoop rt r cj w ns g d) (hw : w < hiW r.prog.length cj)
    (hg : ∀ j ∈ blkGhosts ++ [67, 69, 70, 71, 72], g' j = g j)
    (h74 : g' 74 = g 31 + BitVec.ofNat 64 (8 * (w + 1))) : PLoop rt r cj (w + 1) ns g' d := by
  have e : ∀ j, j ∈ blkGhosts ++ [67, 69, 70, 71, 72] → g' j = g j := hg
  obtain ⟨hb, h1, h2, h3, h4, -, -, hm, h7, h8⟩ := h
  refine ⟨blkG_ghosts (fun j hj => e j (List.mem_append_left _ hj)) hb, h1, ?_, ?_, by omega, hw, ?_,
    ?_, ?_, h8.mono (by omega)⟩
  · rw [e 67 (by decide)]; exact h2
  · rw [e 72 (by decide), e 31 (by decide)]; exact h3
  · rw [h74, e 31 (by decide)]
  · rw [e 69 (by decide), e 70 (by decide), e 71 (by decide)]; exact hm
  · rw [e 71 (by decide)]; omega
end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
