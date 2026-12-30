module

public import ProverX64V3Clmul.Execute.ExecOnce.MemFull
public import ProverX64V3Clmul.Execute.ExecOnce.RunStreams
public import ProverX64V3Clmul.Execute.ExecOnce.RunWords
public import ProverX64V3Clmul.Execute.ExecOnce.WalkKit
import ProverX64V3Clmul.Runtime.Join
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the objects of the walk at 1216

- `startRun`: the model's run at the program's start, on the streams of the parts' loop;
- `runAt_start`: the `Run` in the frame holds it;
- `objs_start`: the `Mem`, the `Run`, the empty `RowSet` and the empty `Vec<Lanes>` hold the walk's first state
  (`WalkMem.ObjsAt`), for the kit with the shared reads `R`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt)
open ProverAsm.Model.Execute (Run)
open ProverX64V3Clmul.Execute.WalkMem (HeldLaws fixedKit ObjsAt)
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The run at the program's start**: the main frame `mf`, the streams that the parts give. -/
def startRun (x : PCx) (mf : Nat) : Run := ⟨0, 0, mf, 0, (modelAt x x.T).2.1.toArray, fun _ ↦ 0⟩

end

public section

variable {c : Call} {g : Nat → BitVec 64} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {d : DataMem}
  {mf nc : Nat}

/-- The counts' block, as a `Vec<u32>`'s. -/
theorem hsBlk_vec (h : nc < 2 ^ 64) (p : BitVec 64) : (⟨BitVec.ofNat 64 nc, p⟩ : VecHdr).block 4 = hsBlk nc p := by
  have e : (BitVec.ofNat 64 nc).toNat = nc := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  unfold VecHdr.block hsBlk
  by_cases h0 : nc = 0
  · subst h0
    rfl
  · rw [ite_eq_right h0, ite_eq_right fun hc ↦ h0 (e.symm.trans (congrArg BitVec.toNat hc))]
    show [(p, 4 * (BitVec.ofNat 64 nc).toNat)] = _
    rw [e]

/-- **The `Run` before the walk**, its counts zeros at ghost 168. -/
theorem runAt_start (hr : RunW c g d) (hG : StrG H ss.length g) (hle : ss.length ≤ H.s.cap.toNat)
    (hlt : ss.length < 2 ^ 32) (hw : WitOf c x.wit x.we) (hP : PSt c x x.T H ss ps hsv) (hS : StrsAt c d H.s.ptr ss)
    (hm : ∀ i < ss.length, Mapped d (H.s.ptr + BitVec.ofNat 64 (40 * i + 24)) 8) (h30 : g 30 = BitVec.ofNat 64 mf)
    (hmf : mf < 2 ^ 32) (h31 : g 31 = BitVec.ofNat 64 nc) (hnc : nc < 2 ^ 64) (hz : Zeros d (g 168) (4 * nc)) :
    SegRun.RunAt d (runA c) H.s (entAt d H.s.ptr) ⟨BitVec.ofNat 64 nc, g 168⟩ nc (startRun x mf) := by
  obtain ⟨hl, hst⟩ := streamsAt hw hP hS hm
  have en : (BitVec.ofNat 64 nc).toNat = nc := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc]
  have a : ∀ o, runA c + BitVec.ofNat 64 o = c.fr.base + BitVec.ofNat 64 (808 + o) := fun o ↦ addr_add _ _ _
  have a8 := a 8
  have a16 := a 16
  have a24 := a 24
  have a272 := a 272
  have a276 := a 276
  have a280 := a 280
  have a264 := a 264
  have a32 : runA c + BitVec.ofNat 64 24 + BitVec.ofNat 64 8 = c.fr.base + BitVec.ofNat 64 840 := by
    rw [a24, addr_add]
  have a40 : runA c + BitVec.ofNat 64 24 + BitVec.ofNat 64 16 = c.fr.base + BitVec.ofNat 64 848 := by
    rw [a24, addr_add]
  have hsl : (g 58).toNat = (startRun x mf).streams.size := by
    show _ = (modelAt x x.T).2.1.toArray.size
    rw [List.size_toArray, hl, hG.g58, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact
    { pc := a272.symm ▸ hr.pc
      fp := a276.symm ▸ hr.fp
      nextFree := by
        have h1 := hr.nextFree
        rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := mf) (b := 2 ^ 64) (by omega), Nat.mod_eq_of_lt hmf] at h1
        exact a280.symm ▸ h1
      steps := a264.symm ▸ hr.steps
      streams := by
        refine ⟨hG.g56 ▸ hr.sCap, ?_, ?_, ?_⟩
        · have h1 := hr.sPtr
          rw [hG.g57] at h1
          exact a8.symm ▸ h1
        · have h1 := hr.sLen
          rw [hsl] at h1
          exact a16.symm ▸ h1
        · rw [← hsl, hG.g58, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact hle
      stream := fun i hi ↦ hst i (by simpa [startRun] using hi)
      counts := by
        have h1 := hr.cCap
        have h2 := hr.cLen
        rw [h31] at h1 h2
        refine ⟨a24.symm ▸ h1, a32.symm ▸ hr.cPtr, ?_, Nat.le_of_eq en.symm⟩
        rw [en] at h2
        exact a40.symm ▸ h2
      count := fun i hi ↦ ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun j hj ↦ by
        rw [addr_add, hz _ (by rw [List.length_replicate]; omega), List.getElem_replicate] }

variable [Kraken.Labels] {u n : Nat} {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64} {v0 v1 : E} {hk : VecHdr}
  {R : BitVec 64 → Prop} {K : HeldLaws}

/-- **The walk's first state in memory**, for the kit with the shared reads `R`. `hR`: they have the program's bytes;
`hsh`: the names are short; `hE`: each stream's entries lie in the reads; `hK`: what the kit says of no row and no lane; `hv`: the caller's `Vec<Lanes>`
is empty; `hpt`, `hvf`: the page table's, the counts' and the caller's buffers as the build reads them. -/
theorem objs_start (hs : MemS c u h pt pg ((n - 1) / 65536 + 1) n (pubCells v0 v1) d) (hn : 2 ≤ n)
    (hu : u < ProverAsm.Model.Hints.maxIndex) (hcap : 8 * pt.cap.toNat < 2 ^ 63)
    (hpt : pt.ptr ≠ 0 ∧ pt.ptr.toNat % 8 = 0) (hvf : WalkMem.VecsForm ⟨BitVec.ofNat 64 nc, g 168⟩ hk)
    (hg : BytesAt d (addrOf anon14) (List.replicate 16 HashTable.ctrlEmpty)) (hal : (addrOf anon14).toNat % 16 = 0)
    (hrun : SegRun.RunAt d (runA c) H.s (entAt d H.s.ptr) ⟨BitVec.ofNat 64 nc, g 168⟩ nc (startRun x mf))
    (hprof : RunW c g d) (hrows : WalkMem.RowSetAt d (runA c + 48#64) noRows)
    (hlen : (modelAt x x.T).2.1.length = ss.length)
    (hS : StrsAt c d H.s.ptr ss) (hsh : ∀ i (hi : i < ss.length), ss[i].1.utf8ByteSize < 2 ^ 32) (hR : ∀ p, ProgIn c p → R p) (hnc : nc < 2 ^ 64)
    (hE : ∀ i (hi : i < (modelAt x x.T).2.1.length),
      (fixedKit R K).Entries d (entAt d H.s.ptr i) (modelAt x x.T).2.1[i])
    (hv : VecHdrAt d c.vec hk 0)
    (hK : K.Held d (runA c + 48#64) c.vec [] #[] (hk.block WalkMem.lanesBytes)) :
    ObjsAt (fixedKit R K) d (memA c) (runA c) c.vec (pubMem u n v0 v1, startRun x mf, #[]) []
      (memBlk pt pg ((n - 1) / 65536 + 1) h u ++ H.s.block 40 ++ hsBlk nc (g 168) ++ hk.block WalkMem.lanesBytes) where
  objs := by
    refine ⟨pubHdrs pt pg h, H.s, entAt d H.s.ptr, ⟨BitVec.ofNat 64 nc, g 168⟩, nc, noRows, hk,
      memFull hs hn hu hcap hg hal hpt, hrun, fun i hi ↦ ?_, ?_, hrows, hv, ?_, ?_⟩
    · have hi' : i < (modelAt x x.T).2.1.length := by simpa [startRun] using hi
      refine ⟨hE i hi', ?_⟩
      obtain ⟨⟨q, ⟨w0, w8, -⟩, hok⟩, -⟩ := hS i (hlen ▸ hi')
      refine ⟨q.toNat, _, w0, w8, hsh i (hlen ▸ hi'), ?_, fun j hj ↦ ?_⟩
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact hok.1
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact hR _ (hok.2.2.2 j hj)
    · have e : runA c + BitVec.ofNat 64 240 = c.fr.base + BitVec.ofNat 64 1048 := addr_add _ _ _
      exact e.symm ▸ hprof.prof
    · rw [noRows_blocks, List.nil_append]
      exact hK
    · rw [pubHdrs_blocks, noRows_blocks, hsBlk_vec hnc, List.append_nil]
      exact ⟨rfl, noRows_form, hvf⟩

#guard_axioms runAt_start
#guard_axioms objs_start

end

end ProverX64V3Clmul.Execute.ExecOnce
