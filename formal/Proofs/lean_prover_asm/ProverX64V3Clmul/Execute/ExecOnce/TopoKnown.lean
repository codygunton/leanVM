module

public import ProverAsm.Contract.Prove.TableShared
public import ProverAsm.Contract.Prove.ImageHere
import ProverX64V3Clmul.Shim.ProgramNew.Valid.Facts
import ProverAsm.Heavy

/-!
# What the walk of `execute_once` must know of the shared memory (x86-64)

A runtime that owns the shared memory (`sharedRt`) says at each point only that its state holds (`ExecVocab.Sh`). Two facts are not in this state, so the walk
would forget them: the number of threads that `Plan::new`'s dispatch found (`TOPOLOGY` may be not detected), and that the prover's statics are in no live
block. `ExecVocab.known` is the same shared memory with both:

- a fact of `TOPOLOGY`'s bytes: from the entry to the dispatch, a `TOPOLOGY` that was detected at the entry has the same bytes (`TopoSince`); from the dispatch
  on, its bytes are those that the dispatch left (`TopoIs`);
- the bytes `K` are shared and in no live block. A call of the library keeps it: a new block has no shared byte. A dispatch keeps it: a new block's bytes were
  the runtime's or unmapped (`known_step`).

`readyVocab_topo`: the pinned prover's ready state at an entry whose `TOPOLOGY` has the bytes that the dispatch left.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Hints (tableLabel tableBytes TableMem)

@[expose] public section

section
variable [Kraken.Labels]

/-- `TOPOLOGY`'s bytes in `d` are those in `w`. -/
def TopoIs (w d : DataMem) : Prop := ∀ p, InRange (addrOf topologyLabel) 24 p → d.get? p = w.get? p

/-- `TOPOLOGY` is not detected: its `Once` word is `3`. -/
def TopoCold (d : DataMem) : Prop := WordAt d (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3

/-- A `TOPOLOGY` that was detected in `w` has the same bytes in `d`. -/
def TopoSince (w d : DataMem) : Prop := ¬ TopoCold w → TopoIs w d

/-- **The same shared memory, with the fact `Q` of `TOPOLOGY`'s bytes, and with the shared bytes `K` in no live block.** -/
def _root_.ProverAsm.Contract.Prove.EntryImage.ExecVocab.known (V : ExecVocab) (K : BitVec 64 → Prop) (Q : DataMem → Prop)
    (hQ : ∀ {d d'}, TopoIs d d' → Q d → Q d') : ExecVocab where
  Sh :=
    { At := fun σ d H ↦ V.Sh.At σ d H ∧ Q d ∧ ∀ q, K q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
      off := fun h ↦ V.Sh.off h.1
      step := fun h h1 h2 h3 h4 h5 h6 ↦ ⟨V.Sh.step h.1 h1 h2 h3 h4 h5 h6, hQ (fun p hp ↦ h3 p (V.topology h.1 p hp)) h.2.1,
        fun q hq ↦ ⟨(h.2.2 q hq).1, fun b hb hin ↦ (h6 b hb).elim (fun hb ↦ (h.2.2 q hq).2 b hb hin) fun hn ↦ hn ⟨q, (h.2.2 q hq).1, hin⟩⟩⟩ }
  writes := V.writes
  frees := V.frees
  topology h := V.topology h.1
  writes_held h := V.writes_held h.1
  frees_held h := V.frees_held h.1
  congr h := V.congr h.1

/-- From the entry `w` to `Plan::new`'s dispatch. -/
abbrev _root_.ProverAsm.Contract.Prove.EntryImage.ExecVocab.sinceTopo (V : ExecVocab) (K : BitVec 64 → Prop) (w : DataMem) : ExecVocab :=
  V.known K (TopoSince w) fun h hd hw p hp ↦ (h p hp).trans (hd hw p hp)

/-- From the dispatch on, which left `TOPOLOGY` as in `w`. -/
abbrev _root_.ProverAsm.Contract.Prove.EntryImage.ExecVocab.withTopo (V : ExecVocab) (K : BitVec 64 → Prop) (w : DataMem) : ExecVocab :=
  V.known K (TopoIs w) fun h hd p hp ↦ (h p hp).trans (hd p hp)

end

end

public section

variable [Kraken.Labels] {V V' : ExecVocab} {rt : Runtime} {K P X H H' : BitVec 64 → Prop} {σ' : RtState} {σ : RtState} {d d' w : DataMem} {T : Nat}

theorem topoIs_at (h : TopoIs w d) (ht : TopologyAt T w) : TopologyAt T d :=
  ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ h _ (inRange_add (by unfold topoBytes at hi; omega))

theorem not_topoCold (h : TopologyAt T d) : ¬ TopoCold d := fun hc ↦ by
  obtain ⟨_, _, -, -, h0, -⟩ := h
  exact absurd (hc.2.symm.trans h0.2) (by decide)

/-- **The runtime with another name of the shared memory's state**, where the new state follows from the old one and `TOPOLOGY`'s bytes. -/
theorem rtAt_known (h : RtAt (sharedRt rt V.Sh K P) σ d) (hS : ∀ r e H, V.Sh.At r e H → TopoIs d e → V'.Sh.At r e H) : RtAt (sharedRt rt V'.Sh K P) σ d := by
  obtain ⟨⟨r, H, e, rfl, h1, h2, ⟨h3, h4⟩, h5⟩, h6⟩ := h
  exact ⟨⟨r, H, e, rfl, h1, h2, ⟨hS r e H h3 fun p hp ↦ (h5 p (.inr (.inl (.inl (V.topology h3 p hp))))).symm, h4⟩, h5⟩, h6⟩

/-- From the names before the dispatch to those after it. -/
theorem rtAt_withTopo {w0 : DataMem} (h : RtAt (sharedRt rt (V.sinceTopo X w0).Sh K P) σ d) : RtAt (sharedRt rt (V.withTopo X d).Sh K P) σ d :=
  rtAt_known h fun _ _ _ h1 h2 ↦ ⟨h1.1, h2, h1.2.2⟩

/-- **`TOPOLOGY` at any later point.** -/
theorem topology_of_rtAt (h : RtAt (sharedRt rt (V.withTopo X w).Sh K P) σ d) (ht : TopologyAt T w) : TopologyAt T d := by
  obtain ⟨⟨r, H, e, rfl, -, -, ⟨h3, -⟩, h5⟩, -⟩ := h
  exact topoIs_at (fun p hp ↦ (h5 p (.inr (.inl (.inl (V.topology h3.1 p hp))))).trans (h3.2.1 p hp)) ht

/-- **A dispatch keeps the bytes `X` out of the live blocks**: a new block's bytes were the runtime's, unmapped or in a freed block, which has none of them. -/
theorem known_step {Fd : BitVec 64 × Nat → Prop} {Q : DataMem → Prop} {hQ : ∀ {d d'}, TopoIs d d' → Q d → Q d'} (h : (V.known X Q hQ).Sh.At σ d H)
    (hv : V.Sh.At σ' d' H') (hq : Q d') (hX : ∀ q, X q → H' q) (hf : ∀ b, Fd b → b ∈ σ.live)
    (hl : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (d.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
      ∃ b', Fd b' ∧ InRange b'.1 b'.2 (b.1 + BitVec.ofNat 64 i)) : (V.known X Q hQ).Sh.At σ' d' H' := by
  refine ⟨hv, hq, fun q hx ↦ ⟨hX q hx, fun b hb hin ↦ ?_⟩⟩
  obtain ⟨h1, h2⟩ := h.2.2 q hx
  obtain ⟨h3, h4, -⟩ := V.Sh.off h.1 q h1
  rcases hl b hb with hb | hs
  · exact h2 b hb hin
  · obtain ⟨i, hi, rfl⟩ := range_exists hin
    rcases hs i hi with hs | hs | ⟨b', hb', hs⟩
    · exact h4 hs
    · rw [Option.isNone_iff_eq_none.mp hs] at h3
      cases h3
    · exact h2 b' (hf b' hb') hs

/-! ## The pinned prover's shared memory -/

section
variable {I : Image} {S : Nat} {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms m : MachineData}

omit [Kraken.Labels] in
private theorem topo_mem : (topologyLabel, 24) ∈ proveImage.statics := by decide +kernel

omit [Kraken.Labels] in
private theorem table_mem : (tableLabel, tableBytes) ∈ proveImage.statics := by decide +kernel

omit [Kraken.Labels] in
private theorem locals_mem : (scratchDtpoffLabel, scratchCellBytes) ∈ proveImage.locals ∧ (workerIdDtpoffLabel, 8) ∈ proveImage.locals ∧
    (inTaskDtpoffLabel, 1) ∈ proveImage.locals ∧ (spawnHooksDtpoffLabel, 16) ∈ proveImage.locals := by decide +kernel

/-- **`TOPOLOGY` in the prover's image** is apart from all else that the ready state names. -/
theorem topoApart_of_image (h : ImageHere proveImage S σ tb off m) (hcw : cell = tb + addrOf workerIdDtpoffLabel) : TopoApart σ tb cell off := by
  have cell' : ∀ {l : Label × Nat}, l ∈ proveImage.locals → ∀ p, InRange (tb + addrOf l.1) l.2 p → ¬ InRange (addrOf topologyLabel) 24 p := fun hl p hp ↦
    obj_disjoint h.link (a := .cell _) (b := .static (topologyLabel, 24)) hl topo_mem (fun e ↦ Obj.noConfusion e) hp
  obtain ⟨l1, l2, l3, l4⟩ := locals_mem
  refine ⟨fun b hb p hp ht ↦ ((h.image _ (Obj.region (o := .static (topologyLabel, 24)) topo_mem)).2 p ht).2 b hb hp,
    fun l hl hn p hp ↦ obj_disjoint h.link (a := .static l) (b := .static (topologyLabel, 24)) (proveImage_statics.statics l hl) topo_mem
      (fun e ↦ hn (by injection e with e; rw [e])) hp, fun p hp ↦ ?_⟩
  rcases hp with hp | hp | hp | hp
  · refine cell' l1 p ?_
    unfold scratchCell at hp
    rwa [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from h.loader.scratch] at hp
  · exact cell' l2 p (hcw ▸ hp)
  · exact cell' l3 p hp
  · exact cell' l4 p hp

/-- **The ready state at an entry with the `TOPOLOGY` that the dispatch left**: `d'` is `d` with these bytes, which are `d`'s if it was detected there. -/
theorem readyVocab_topo (h : ((readyVocab tb cell off σs ms).sinceTopo X d).Sh.At σ d H) (hI : ImageHere proveImage S σ tb off m)
    (hla : LiveApart σ d) (hm : ∀ q, (d'.get? q).isSome = (d.get? q).isSome) (hs : SameOutside d d' (InRange (addrOf topologyLabel) 24))
    (hw : TopoSince d d') (hT : T < 2 ^ 64) (ht : TopologyAt T d') : ((readyVocab tb cell off σs ms).withTopo X d').Sh.At σ d' H := by
  refine ⟨?_, fun _ _ ↦ rfl, h.2.2⟩
  have hk : Kept d d' := fun q hq ↦ by rw [hm]; exact hq
  have hla' : LiveApart σ d' := ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hla.2.2 b hb).1 i hi), (hla.2.2 b hb).2⟩⟩
  by_cases hc : TopoCold d
  swap
  · -- detected before: the same memory
    have e : ∀ q, d'.get? q = d.get? q := fun q ↦ by
      by_cases hq : InRange (addrOf topologyLabel) 24 q
      · exact hw hc q hq
      · exact hs q hq
    exact (readyVocab tb cell off σs ms).Sh.step h.1 ⟨rfl, rfl⟩ hla' (fun p _ ↦ e p) (fun p hp ↦ ((readyVocab tb cell off σs ms).Sh.off h.1 p hp).2.1)
      (fun _ hb _ ↦ hb) fun _ hb ↦ .inl hb
  obtain ⟨H₁, H₂, ⟨⟨M, hr, hH₁⟩, hoff, hcw, hth⟩, h2, hap, hH⟩ := h.1
  have ha := topoApart_of_image hI hcw
  have hpool : ∀ i < 16, d'.get? (addrOf poolLabel + BitVec.ofNat 64 i) = d.get? (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    hs _ (ha.stat (poolLabel, 16) (by decide +kernel) (by decide +kernel) _ (inRange_add hi))
  refine ⟨H₁, H₂, ⟨⟨M, hr.detect ha hc hk hs hT ht (fun b hb ↦ ?_), hH₁⟩, fun p hp ↦ ⟨hk p (hoff p hp).1, (hoff p hp).2⟩, hcw, hth.1, fun hu ↦ ?_⟩, ?_, hap, hH⟩
  · exact ProverX64V3Clmul.Shim.ProgramNew.gPowBlocks_live hr.tables hb
  · obtain ⟨h1, h3⟩ := hth.2 hu
    refine ⟨h1, fun hn ↦ h3 (WordAt.of_agree hn fun i hi ↦ ?_)⟩
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (hpool _ (show 8 + i < 16 by omega)).symm
  · obtain ⟨t, h3, h4, h5⟩ := id h2
    refine tableShared.step h2 ⟨rfl, rfl⟩ hla' (fun p hp ↦ hs p ?_) (fun p hp ↦ (h5 p hp).2.1) (fun _ hb _ ↦ hb) fun _ hb ↦ .inl hb
    rcases (h4 p).1 hp with hp | ⟨g, rfl, b, hb, hp⟩
    · exact obj_disjoint hI.link (a := .static (tableLabel, tableBytes)) (b := .static (topologyLabel, 24)) table_mem topo_mem
        (fun e ↦ absurd e (by decide +kernel)) hp
    · exact ha.live b (h3.2.2.2.2.2.2.2.1 b hb).1 p hp

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.rtAt_withTopo
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.topology_of_rtAt
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.readyVocab_topo
