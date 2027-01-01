module

public import ProverX64V3Clmul.Execute.ExecOnce.MemCount
import ProverX64V3Clmul.Execute.ExecOnce.PostKit
import ProverX64V3Clmul.Hints.Words
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the memory and the counts, from the marks (1026) to the lookup of `DBG_PROF` (1153)

- `HintB`: the bytes of `GPow::new`'s constants; `hintB_agree`, `hintB_at`: they are the entry's at a cut;
- `PubIn`: the public input in cells 0 and 1;
- `mem_run`: `GPow::new`, `Mem::grow`, the two `m.put`s and `bytecode_count`, or an allocation fails.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (Cell)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr GPowNewAllocSpec gpowNewFrame lookupLabels)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The bytes of `GPow::new`'s constants.** -/
def HintB [Kraken.Labels] (d : DataMem) : Prop :=
  (∀ l ∈ lookupLabels, BytesAt d (addrOf l) ProverX64V3Clmul.Field.Inv.spillBytes) ∧
    ProverX64V3Clmul.Field.Inv.FrobeniusAt d (addrOf ProverX64V3Clmul.Field.Inv.frobLabel)

/-- The first cells: the public input `v0`, `v1` in cells 0 and 1, the others unwritten. -/
def pubCells (v0 v1 : E) : Nat → Cell := putC (putC (fun _ ↦ Cell.unwritten) 0 v0) 1 v1

end

public section

section
variable [Kraken.Labels] {c : Call} {bl : List Region} {M : DataMem → Prop} {d d' : DataMem}

theorem hintB_agree (h : HintB d)
    (h1 : ∀ l ∈ lookupLabels, ∀ i < 16, d'.get? (addrOf l + BitVec.ofNat 64 i) = d.get? (addrOf l + BitVec.ofNat 64 i))
    (h2 : ∀ i < 6144, d'.get? (addrOf ProverX64V3Clmul.Field.Inv.frobLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf ProverX64V3Clmul.Field.Inv.frobLabel + BitVec.ofNat 64 i)) : HintB d' := by
  refine ⟨fun l hl ↦ ProverX64V3Clmul.Hints.BytesAt.of_agree (h.1 l hl) fun i hi ↦
    h1 l hl i (by simpa [ProverX64V3Clmul.Field.Inv.spillBytes] using hi), fun j hj i hi ↦ ?_⟩
  refine ProverX64V3Clmul.Hints.kword_of_agree (h.2 j hj i hi) fun t ht ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h2 _ (by omega)

/-- The constants' bytes are held: they lie in areas of the entry. -/
theorem hintB_held (hro : HintRo c M) : HeldM c bl HintB := fun _ _ hs h ↦
  hintB_agree h (fun l hl i hi ↦ hs _ (held_area (hro.look l hl).1 i hi)) fun i hi ↦ hs _ (held_area hro.frob i hi)

/-- The constants for a memory fact that has their bytes. -/
theorem HintRo.with (hro : HintRo c M) {M' : DataMem → Prop} (hb : ∀ d, M' d → HintB d) : HintRo c M' :=
  ⟨hro.look, hro.frob, hro.errno, hb⟩

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState}

/-- **The constants' bytes at a cut** are the entry's. -/
theorem hintB_at (he : Entry c) (hro : HintRo c (· = c.m0.dmem)) {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = baseRs ++ more) (hd : A.dirty = lim0) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtD k c D A P g st) (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i)) :
    HintB st.data.dmem :=
  hintB_agree (hro.bytes _ rfl)
    (fun l hl i hi ↦ area_sameD he hrs hd hA (hro.look l hl).1 hi (hD _ _ (hro.look l hl).1 i hi)) fun i hi ↦
      area_sameD he hrs hd hA hro.frob hi (hD _ _ hro.frob i hi)

/-- **The memory and the counts**, from 1026 to 1153: `g = GPow::new(max(nc + 2, mf))`, the pages up to cell
`max(mf, 2) - 1`, the public input, `nc` zero counts; or an allocation fails. `hlive` is a fact of the entry: no live
block meets the function's frame. -/
theorem mem_run (hp : Placed code k) (he : Entry c) (hl : EoLabs c) {Sg Sm : Nat} (hSg : Sg + gpowNewFrame = c.S)
    (hSm : Sm + Grow.growFrame = c.S) (hnew : GPowNewAllocSpec c.rt Sg) (hcpy : MemcpySpec c.rt c.S)
    (hgrow : Grow.GrowHoleAbortSpec c.rt Sm) (hcal : CallocSpec c.rt c.S)
    (hlive : ∀ b ∈ c.σ.live, Apart b.1 b.2 c.fr.base (frameSize + 8)) (hro : HintRo c (· = c.m0.dmem))
    (hD : ∀ a n, c.fr.Area a n → ∀ i < n, ¬ D (a + BitVec.ofNat 64 i)) (hM : HeldM c bl M) (hnd : bl.Nodup)
    {mf nc : Nat} (h30 : g 30 = BitVec.ofNat 64 mf) (h31 : g 31 = BitVec.ofNat 64 nc)
    (h36 : g 36 = BitVec.ofNat 64 (max mf 2)) (hmf : mf < 2 ^ 32) (hnc : 4 * (nc + 2) < 2 ^ 64)
    (hu : max (nc + 2) mf < ProverAsm.Model.Hints.maxIndex) {v0 v1 : E} (hv0 : PubAt c v0 0) (hv1 : PubAt c v1 24)
    (hA : AtD k c D c1026 (PAft c g0 bl M) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ g' h pt pg, (∀ j < 163, g' j = g j) ∧
      AtD k c D c1153 (PMem c g0 (hsBlk nc (g' 168) ++ bl) (CntM (fun d ↦ M d ∧ HintB d) (g' 168) nc)
        (max (nc + 2) mf) h pt pg ((max mf 2 - 1) / 65536 + 1) (max mf 2) (pubCells v0 v1)) g' st' ∧
        g' 168 ≠ 0 ∧ (g' 168).toNat % 4 = 0) st := by
  have hP : PAft c g0 bl M g st.data := hA.p
  have hB := hintB_at he hro (more := [(52, 32), (156, 16)]) rfl rfl hA hD
  have hM1 : HeldM c bl fun d ↦ M d ∧ HintB d := fun d d' hs hd ↦ ⟨hM d d' hs hd.1, hintB_held hro d d' hs hd.2⟩
  have hA1 : AtD k c D c1026 (PAft c g0 bl fun d ↦ M d ∧ HintB d) g st :=
    { hA with p := { df := hP.df, ghosts := hP.ghosts, rt := hP.rt, mem := ⟨hP.mem, hB⟩ } }
  refine (c1026_step hp he hl hSg hnew hM1 (hro.with fun _ hd ↦ hd.2) h30 h31 (by omega) (by omega) hu hA1).bind
    fun s1 hh ↦ hh.elim (fun hh ↦ .done _ (.inl hh)) fun ⟨g1, h, k1, h1⟩ ↦ ?_
  refine (c1052_step hp he hl hcpy hM1 h1).bind fun s2 hh ↦ hh.elim (fun hh ↦ .done _ (.inl hh)) fun ⟨g2, k2, h2⟩ ↦ ?_
  refine (c1070_step hp he hl hSm hgrow hlive hM1 hnd ((k2 36).trans ((k1 36).trans h36)) (by omega) (by omega)
    h2).bind fun s3 hh ↦ hh.elim (fun hh ↦ .done _ (.inl hh)) fun ⟨g3, pt, pg, k3, p3, h3⟩ ↦ ?_
  refine (puts_run hp he hl hM1 hD (Nat.succ_pos _) (by omega) (by omega) (by omega) p3 hv0 hv1 h3).bind
    fun s4 ⟨g4, k4, h4⟩ ↦ ?_
  have k : ∀ j < 163, g4 j = g j := fun j hj ↦
    (k4 j hj).trans ((k3 j (by omega)).trans ((k2 j).trans (k1 j)))
  exact (count_run hp he hl hcal hM1 ((k 31 (by decide)).trans h31) (by omega) h4).mono fun s5 hh ↦
    hh.imp_right fun ⟨g5, k5, h5⟩ ↦ ⟨g5, h, pt, pg, fun j hj ↦ (k5 j hj).trans (k j hj), h5⟩

#guard_axioms mem_run

end

end ProverX64V3Clmul.Execute.ExecOnce
