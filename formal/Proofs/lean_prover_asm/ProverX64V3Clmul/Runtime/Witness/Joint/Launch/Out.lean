import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.SegRows
import ProverX64V3Clmul.Execute.SegRun.Worker.Fixups
import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
import ProverX64V3Clmul.Execute.SegWalk.Kit.Walk
import ProverX64V3Clmul.Execute.SegWalk.Kit.Fresh
import ProverAsm.Heavy

/-!
# A segment's result in memory

The segment from the iteration `a` ended at its stop (`outK a`). Its output has 584 bytes, and it owns four blocks: the stream, the counts, the chunks' `Vec` and one chunk of eight jumps.

- `oW`: the output's words; `OutHas`: the output and its blocks have their bytes; `outBl`: the blocks;
- **`outAt_of`**, `heap_of`, `fix_of`, `outRows_of`: what the join says of such an output.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr VecHdrAt InRegions)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Over Segment)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk.Loop (HeapParts heapBlocks)
open ProverX64V3Clmul.Execute.SegWalk.Kit (HeapAt emptyHT emptyHT_rep rawTable_empty genTable_empty)
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open Cells1216 (wf)

/-- **The words of the output** of the segment from `a`: its run with the stream at `st`, the counts at `cn` and the chunks' `Vec` at `ro`; its segment with four empty tables at `gr`; no Keccak step. -/
def oW (gr st cn ro : BitVec 64) (a j : Nat) : BitVec 64 :=
  if j < 36 then raW st cn ro 1 1 8 (a + 8) 8 j else
  match j with
  | 37 => 8 | 40 => 4 | 43 => 8 | 47 => gr | 51 => gr | 55 => gr | 60 => gr
  | 64 => BitVec.ofNat 64 (F a + F (a + 8) * 2 ^ 32) | 65 => BitVec.ofNat 64 (N0 + N0 * 2 ^ 32) | 66 => BitVec.ofNat 64 (F (a + 8) + F (a + 9) * 2 ^ 32)
  | 67 => BitVec.ofNat 64 (F (a + 8)) | 68 => BitVec.ofNat 64 (F 5 + 2 * 2 ^ 32) | 71 => 8 | _ => 0

/-- **The output at `o` and its blocks have their bytes.** -/
structure OutHas (d : DataMem) (gr en o st cn ro ck : BitVec 64) (a : Nat) : Prop where
  out : Has d (o, 584, wf (oW gr st cn ro a))
  stream : Has d (st, 40, wf (stW en (a + 8)))
  counts : Has d (cn, 4, wf fun _ ↦ BitVec.ofNat 64 8)
  outer : Has d (ro, 24, wf (ckW ck 8))
  chunk : Has d (ck, 393216, wf (rowW a))

/-- The output's blocks. -/
def outBl (st cn ro ck : BitVec 64) : List Region := [(st, 40), (cn, 4), (ro, 24), (ck, 393216)]

section
variable {d : DataMem} {gr en o st cn ro ck : BitVec 64} {a : Nat}

theorem OutHas.run (h : OutHas d gr en o st cn ro ck a) : Has d (o, 288, wf (raW st cn ro 1 1 8 (a + 8) 8)) := fun i hi ↦ by
  have hi : i < 288 := hi
  refine (h.out i (by show i < 584; omega)).trans (congrArg some ?_)
  show UInt8.ofNat ((oW gr st cn ro a (i / 8)).toNat / 256 ^ (i % 8)) = UInt8.ofNat ((raW st cn ro 1 1 8 (a + 8) 8 (i / 8)).toNat / 256 ^ (i % 8))
  rw [show oW gr st cn ro a (i / 8) = raW st cn ro 1 1 8 (a + 8) 8 (i / 8) from ite_eq_left (by omega)]

private theorem add_o (x y : Nat) : o + BitVec.ofNat 64 x + BitVec.ofNat 64 y = o + BitVec.ofNat 64 (x + y) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A word of the segment, at its byte `y`. -/
private theorem wo (h : OutHas d gr en o st cn ro ck a) (x y m : Nat) {v : Nat} (h1 : (x + y) % 8 + m ≤ 8) (h2 : (x + y) / 8 * 8 + 8 ≤ 584)
    (hv : (oW gr st cn ro a ((x + y) / 8)).toNat / 256 ^ ((x + y) % 8) % 256 ^ m = v) : WordAt d (o + BitVec.ofNat 64 x + BitVec.ofNat 64 y) m v := by
  have := has_part h.out ((x + y) / 8) ((x + y) % 8) m h1 (by omega) hv
  rwa [Nat.div_add_mod, ← add_o] at this

private theorem ve (h : OutHas d gr en o st cn ro ck a) (x y : Nat) (p : BitVec 64) (h8 : (x + y) % 8 = 0) (hn : x + y + 24 ≤ 584) (h0 : oW gr st cn ro a ((x + y) / 8) = 0) (h1 : oW gr st cn ro a ((x + y) / 8 + 1) = p)
    (h2 : oW gr st cn ro a ((x + y) / 8 + 2) = 0) : VecHdrAt d (o + BitVec.ofNat 64 x + BitVec.ofNat 64 y) ⟨0, p⟩ 0 := by
  rw [add_o]
  exact has_vec h.out (x + y) ⟨0, p⟩ 0 h8 hn h0 h1 h2 (Nat.le_refl _)

/-- An empty table's four words. -/
private structure Emp (d : DataMem) (x gr : BitVec 64) : Prop where
  ptr : WordAt d x 8 gr.toNat
  mask : WordAt d (x + 8#64) 8 0
  growth : WordAt d (x + 16#64) 8 0
  items : WordAt d (x + 24#64) 8 0

private theorem emp (h : OutHas d gr en o st cn ro ck a) (y : Nat) (hy : y = 88 ∨ y = 120 ∨ y = 152 ∨ y = 192) : Emp d (o + 288#64 + BitVec.ofNat 64 y) gr := by
  have w : ∀ k v, (288 + y + k) % 8 = 0 → 288 + y + k + 8 ≤ 584 → (oW gr st cn ro a ((288 + y + k) / 8)).toNat = v → WordAt d (o + 288#64 + BitVec.ofNat 64 y + BitVec.ofNat 64 k) 8 v := fun k v h1 h2 h3 ↦ by
    rw [show (288#64 : BitVec 64) = BitVec.ofNat 64 288 from rfl, add_o, add_o]
    exact has_word h.out _ v (by omega) (by omega) (by rw [← Nat.add_assoc]; exact h3)
  have w0 : WordAt d (o + 288#64 + BitVec.ofNat 64 y + BitVec.ofNat 64 0) 8 gr.toNat := by
    rcases hy with rfl | rfl | rfl | rfl <;> exact w 0 _ rfl (by decide) rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  exact ⟨w0, by rcases hy with rfl | rfl | rfl | rfl <;> exact w 8 _ rfl (by decide) rfl, by rcases hy with rfl | rfl | rfl | rfl <;> exact w 16 _ rfl (by decide) rfl,
    by rcases hy with rfl | rfl | rfl | rfl <;> exact w 24 _ rfl (by decide) rfl⟩

/-- An empty table of the model. -/
def noTab (V : Type) (v : V) : ProverAsm.Model.Segments.RawTable V := ⟨0, 0, fun _ ↦ HashTable.ctrlEmpty, fun _ ↦ 0, fun _ ↦ v⟩

private theorem noTab_full {V : Type} {v : V} (i : Nat) : ¬ ((noTab V v).ctrl i).toNat < 0x80 := by
  show ¬ HashTable.ctrlEmpty.toNat < 0x80
  decide

theorem noTab_rep {V : Type} {v : V} {mp : Nat → Option V} (h : ∀ k, mp k = none) : (noTab V v).Rep mp :=
  { full := fun i _ hf ↦ absurd hf (noTab_full i), reach := fun k v hk ↦ (by rw [h] at hk; cases hk), items := fun _ k ↦ h k }

/-- The segment's tables. -/
def outT (gr : BitVec 64) : SegTables := ⟨⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 8⟩, gr, noTab _ Cell.unwritten, gr, noTab _ ⟨Cell.unwritten, 0, 0⟩, gr, noTab _ []⟩

/-- The output's headers. -/
def outH (gr en st cn : BitVec 64) : OutHdrs := ⟨⟨1, st⟩, fun _ ↦ (en, 22), ⟨1, cn⟩, 1, outT gr, ⟨0, 8⟩⟩

/-- **The output holds the segment's result.** -/
theorem outAt_of (h : OutHas d gr en o st cn ro ck a) (ha : a + 8 < 30) (hen : en ≠ 0) (hg : BytesAt d gr (List.replicate 16 HashTable.ctrlEmpty)) : OutAt d o (outH gr en st cn) (outK a) := by
  have hF : ∀ k, F k = 65536 + 2 * k := fun _ ↦ rfl
  have e0 := emp h 88 (.inl rfl)
  have e1 := emp h 120 (.inr (.inl rfl))
  have e2 := emp h 152 (.inr (.inr (.inl rfl)))
  have byt : ∀ j < 0 + 16, d.get? (gr + BitVec.ofNat 64 j) = some HashTable.ctrlEmpty := fun j hj ↦ by
    have hj : j < 16 := by omega
    refine (hg j (by simpa using hj)).trans ?_
    rw [List.getElem_replicate]
  have hev := ve h 288 0 8 rfl (by decide) rfl rfl rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hev
  have hla := ve h 560 0 8 rfl (by decide) rfl rfl rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hla
  have t : ∀ {lo hi : Nat}, lo < 2 ^ 32 → hi < 2 ^ 32 → (BitVec.ofNat 64 (lo + hi * 2 ^ 32)).toNat = lo + hi * 2 ^ 32 := fun h1 h2 ↦ by rw [BitVec.toNat_ofNat]; omega
  have tp : ∀ lo hi : Nat, lo < 2 ^ 32 → hi < 2 ^ 32 → (lo + hi * 2 ^ 32) / 256 ^ 4 % 256 ^ 4 = hi := fun lo hi h1 h2 ↦ by
    rw [show (256 : Nat) ^ 4 = 4294967296 from rfl]
    omega
  have t4 := t (lo := F a) (hi := F (a + 8)) (by rw [hF]; omega) (by rw [hF]; omega)
  have t6 := t (lo := F (a + 8)) (hi := F (a + 9)) (by rw [hF]; omega) (by rw [hF]; omega)
  have f1 := hF a
  have f2 := hF (a + 8)
  have f3 := hF (a + 9)
  refine ⟨run_of h.run h.stream h.counts hen (by omega) (by decide) (by decide), ?_, hla⟩
  exact {
    events := hev
    event := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    fixups := ve h 288 24 4 rfl (by decide) rfl rfl rfl
    fixup := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    pending := ve h 288 48 8 rfl (by decide) rfl rfl rfl
    seeds := ⟨⟨e0.ptr, e0.mask, e0.items, byt⟩, fun i _ hf ↦ absurd hf (noTab_full i), noTab_rep fun _ ↦ rfl⟩
    overlay := ⟨⟨e1.ptr, e1.mask, e1.items, byt⟩, fun i _ hf ↦ absurd hf (noTab_full i), noTab_rep fun _ ↦ rfl⟩
    links := ⟨⟨e2.ptr, e2.mask, e2.items, byt⟩, fun i _ hf ↦ absurd hf (noTab_full i), ⟨fun _ ↦ none, noTab_rep fun _ ↦ rfl, fun _ ↦ rfl⟩, fun i _ hf ↦ absurd hf (noTab_full i)⟩
    own := ⟨wo h 288 224 4 (by decide) (by decide) (by show (BitVec.ofNat 64 (F a + F (a + 8) * 2 ^ 32)).toNat / 256 ^ 0 % 256 ^ 4 = F a; rw [t4]; omega),
      wo h 288 228 4 (by decide) (by decide) (by show (BitVec.ofNat 64 (F a + F (a + 8) * 2 ^ 32)).toNat / 256 ^ 4 % 256 ^ 4 = F (a + 8); rw [t4]; exact tp _ _ (by rw [hF]; omega) (by rw [hF]; omega)),
      wo h 288 232 4 (by decide) (by decide) (by show (BitVec.ofNat 64 (N0 + N0 * 2 ^ 32)).toNat / 256 ^ 0 % 256 ^ 4 = N0; decide),
      wo h 288 236 4 (by decide) (by decide) (by show (BitVec.ofNat 64 (N0 + N0 * 2 ^ 32)).toNat / 256 ^ 4 % 256 ^ 4 = N0; decide)⟩
    next := ⟨wo h 288 240 4 (by decide) (by decide) (by show (BitVec.ofNat 64 (F (a + 8) + F (a + 9) * 2 ^ 32)).toNat / 256 ^ 0 % 256 ^ 4 = F (a + 8); rw [t6]; omega),
      wo h 288 244 4 (by decide) (by decide) (by show (BitVec.ofNat 64 (F (a + 8) + F (a + 9) * 2 ^ 32)).toNat / 256 ^ 4 % 256 ^ 4 = F (a + 9); rw [t6]; exact tp _ _ (by rw [hF]; omega) (by rw [hF]; omega))⟩
    used := wo h 288 248 8 (by decide) (by decide) (by show (BitVec.ofNat 64 (F (a + 8))).toNat / 256 ^ 0 % 256 ^ 8 = F (a + 8); rw [BitVec.toNat_ofNat]; omega)
    parLo := wo h 288 256 4 (by decide) (by decide) (by show (BitVec.ofNat 64 (F 5 + 2 * 2 ^ 32)).toNat / 256 ^ 0 % 256 ^ 4 = F 5; decide)
    counts := wo h 288 260 4 (by decide) (by decide) (by show (BitVec.ofNat 64 (F 5 + 2 * 2 ^ 32)).toNat / 256 ^ 4 % 256 ^ 4 = 2; decide)
    abandoned := wo h 288 264 1 (by decide) (by decide) (by show (0 : BitVec 64).toNat / 256 ^ 0 % 256 ^ 1 = 0; decide) }

/-- The rows' tables. -/
def outRs (ro ck : BitVec 64) (t : Nat) : SegWalk.RowTable := if t = 4 then ⟨⟨1, ro⟩, [(⟨16384, ck⟩, 8)], 8⟩ else ⟨⟨0, 8⟩, [], 0⟩

/-- **The output owns its four blocks.** `rg`: the read-only data, with the empty group `gr`. -/
theorem heap_of {rg : List Region} (h : OutHas d gr en o st cn ro ck a) (ha : a + 8 < 30) (hen : en ≠ 0) (hg : BytesAt d gr (List.replicate 16 HashTable.ctrlEmpty)) (hal : gr.toNat % 16 = 0)
    (hro : ∀ p, InRange gr 16 p → InRegions rg p) : HeapAt rg d o (o + 288#64) (o + 560#64) (outK a).1 (outK a).2.1 (outK a).2.2 (outBl st cn ro ck) := by
  have H := outAt_of h ha hen hg
  have e0 := emp h 88 (.inl rfl)
  have e1 := emp h 120 (.inr (.inl rfl))
  have e2 := emp h 152 (.inr (.inr (.inl rfl)))
  have e3 := emp h 192 (.inr (.inr (.inr rfl)))
  obtain ⟨-, hR⟩ := rows1_of h.run h.outer (by decide) (by decide)
  refine ⟨⟨1, st⟩, fun _ ↦ (en, 22), ⟨1, cn⟩, 1, outT gr, ⟨outT gr, ⟨gr, emptyHT (fun _ ↦ 0) 0⟩, []⟩, outRs ro ck, [], H.run, H.seg, ?_, ?_, fun e he ↦ ?_⟩
  · refine {
      hx := rfl
      seedsGen := genTable_empty e0.ptr e0.mask e0.growth e0.items hal hg rfl rfl (fun _ ↦ rfl) (fun _ ↦ 0) (fun _ ↦ rfl) (Vector.replicate 36 0)
      overGen := genTable_empty e1.ptr e1.mask e1.growth e1.items hal hg rfl rfl (fun _ ↦ rfl) (fun _ ↦ 0) (fun _ ↦ rfl) (Vector.replicate 44 0)
      linksGen := genTable_empty e2.ptr e2.mask e2.growth e2.items hal hg rfl rfl (fun _ ↦ rfl) (fun _ ↦ 0) (fun _ ↦ rfl) (Vector.replicate 28 0)
      cache := ⟨rawTable_empty _ _ e3.ptr e3.mask e3.growth e3.items hal hg, fun _ ↦ none, emptyHT_rep _ _ _, fun _ ↦ rfl⟩
      pending := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
      nbump := wo h 288 265 1 (by decide) (by decide) (by show (0 : BitVec 64).toNat / 256 ^ 1 % 256 ^ 1 = 0; decide)
      linkVecs := ⟨fun _ ↦ ⟨0, 0⟩, by simp [Execute.linkBlocks, outT, noTab, HashTable.ctrlEmpty], fun i _ hf ↦ absurd hf (noTab_full i)⟩
      rows := fun t ht ↦ ?_
      counts := fun t ht ↦ ?_
      prof := has_word h.run 240 (2 ^ 64 - 1) rfl (by decide) rfl
      lanes := ⟨⟨0, 8⟩, H.lanes, rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero j), by decide⟩ }
    · have h1 := hR t ht
      rw [show o + 48#64 + BitVec.ofNat 64 (32 * t) = o + BitVec.ofNat 64 (48 + 32 * t) from add_o 48 (32 * t)] at h1
      obtain ⟨k1, k2, k3, k4⟩ := h1
      by_cases h4 : t = 4
      · subst h4
        have hc := k4 0 Nat.one_pos
        exact ⟨k1, fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; exact hc.2, k2, fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; rfl,
          fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; rfl, by show 1 = (8 + 16384 - 1) / 16384; rfl, by show 24 * 1 < 2 ^ 63; decide⟩
      · rw [ite_eq_right h4] at k2
        unfold outRs
        rw [ite_eq_right h4]
        have ht' : WalkMem.tableHdr (rh1 ro ck) t = ⟨⟨0, 8⟩, []⟩ := by
          rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [ht'] at k1
        exact ⟨k1, fun i hi ↦ absurd hi (Nat.not_lt_zero i), k2, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ absurd hi (Nat.not_lt_zero i), by show 0 = (0 + 16384 - 1) / 16384; rfl, by decide⟩
    · show (outRs ro ck t).count = if t = 4 then 8 else 0
      unfold outRs
      split <;> rfl
  · simp [heapBlocks, outBl, VecHdr.block, SegWalk.SegHdrs.blocks, seedBlock, outT, noTab, HashTable.block, emptyHT, SegWalk.rowBlocks, SegWalk.RowTable.blocks, SegWalk.rowBytes, outRs, List.range_succ]
  · have hee : e = gr := by
      simp [SegWalk.emptyCtrls, outT, noTab, emptyHT] at he
      exact he
    rw [hee]
    exact hro

/-- **The output has no fixup.** -/
theorem fix_of (h : OutHas d gr en o st cn ro ck a) : ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d o (outK a).2.1 fp ctrl tt cp nch addr fx ∧
    ∀ q, SegFixupsReads o fp ctrl (outK a).2.1.fixups.size tt.mask cp nch q → InRange o outBytes q ∨ InRegions (outBl st cn ro ck) q := by
  have e1 := emp h 120 (.inr (.inl rfl))
  have hb : o + 288#64 + BitVec.ofNat 64 120 = o + 408#64 := add_o 288 120
  rw [hb] at e1
  have sub : ∀ x n q, x + n ≤ 584 → InRange (o + BitVec.ofNat 64 x) n q → InRange o outBytes q := fun x n q hx hq ↦ by
    unfold InRange outBytes at *
    bv_omega
  refine ⟨_, 4, gr, noTab _ ⟨Cell.unwritten, 0, 0⟩, fun t ↦ if t = 4 then ro else 8, fun t ↦ if t = 4 then 1 else 0, fun _ ↦ 0, {
    vecPtr := has_word h.out 320 4 rfl (by decide) rfl
    vecLen := has_word h.out 328 0 rfl (by decide) rfl
    fpLow := by show 4 + 12 * 0 < 2 ^ 64; decide
    fixup := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    table := ⟨e1.ptr, e1.mask, e1.items, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), fun _ j _ ↦ by show 0x80 ≤ HashTable.ctrlEmpty.toNat; decide, fun j _ hf ↦ absurd hf (noTab_full j), fun j _ hf ↦ absurd hf (noTab_full j)⟩
    rep := noTab_rep fun _ ↦ rfl
    chunks := fun t ht ↦ ?_
    count := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    cell := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    list := rfl }, fun q hq ↦ ?_⟩
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨has_word h.out _ _ rfl (by decide) rfl, has_word h.out _ _ rfl (by decide) rfl⟩
  · rcases hq with hq | hq | ⟨t, ht, hq⟩ | ⟨i, hi, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨t, ht, c, hc, hq⟩
    · exact .inl (sub 320 16 q (by decide) hq)
    · exact .inl (sub 408 32 q (by decide) hq)
    · exact .inl (sub _ 16 q (by omega) hq)
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd h0 (Nat.lt_irrefl 0)
    · exact absurd h0 (Nat.lt_irrefl 0)
    · by_cases h4 : t = 4
      · subst h4
        obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
        refine .inr ⟨(ro, 24), by simp [outBl], ?_⟩
        have hq : InRange (ro + BitVec.ofNat 64 (24 * 0 + 8)) 16 q := hq
        unfold InRange at *
        bv_omega
      · have hc : c < if t = 4 then 1 else 0 := hc
        rw [ite_eq_right h4] at hc
        exact absurd hc (Nat.not_lt_zero c)

/-- **The output has its walk's rows.** -/
theorem outRows_of (h : OutHas d gr en o st cn ro ck a) (ha : a + 8 < 23) (hro : ro ≠ 0 ∧ ro.toNat % 8 = 0) (hck : ck.toNat % 8 = 0) :
    RowsRan thePlan (.at 0 0 (a + 8)) (SegSt a 0) (o + 48#64) (outBl st cn ro ck) d := fun prog hp ↦ by
  obtain ⟨rs, h1, h4, h0⟩ := seg_rows ha hp
  obtain ⟨hl, hR⟩ := rows1_of h.run h.outer (by decide) (by decide)
  refine ⟨rs, rh1 ro ck, h1, ⟨hl, fun j hj ↦ ?_⟩, ?_, fun r hr ↦ ?_⟩
  · have hT := hR j hj
    by_cases hj4 : j = 4
    · subst hj4
      rw [h4]
      rw [ite_eq_left rfl] at hT
      refine ⟨by rw [List.length_map, List.length_range]; exact hT, fun i fs hi f hf ↦ ?_⟩
      rw [List.getElem?_map] at hi
      obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.1 hi
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hi'
      rw [List.getElem_range] at hf
      rw [List.length_range] at hlt
      have := row_at h.chunk hlt (by decide) (by omega) f hf
      have e : WalkMem.rowAddr (WalkMem.tableHdr (rh1 ro ck) 4) (WalkMem.rowBytes.getD 4 0) i = ck + BitVec.ofNat 64 (24 * i) := by
        unfold WalkMem.rowAddr WalkMem.chunkRows
        rw [show i / 16384 = 0 by omega, show i % 16384 = i by omega]
        rfl
      rw [e]
      exact this
    · rw [h0 j hj4]
      rw [ite_eq_right hj4] at hT
      exact ⟨hT, fun i fs hi ↦ by cases hi⟩
  · rw [rh1_blocks]
    exact List.sublist_append_right [(st, 40), (cn, 4)] _
  · simp only [rh1, List.mem_cons, List.not_mem_nil, or_false] at hr
    have n8 : ((8 : BitVec 64) ≠ 0 ∧ (8 : BitVec 64).toNat % 8 = 0) := ⟨by decide, by decide⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨n8, fun v hv ↦ by cases hv⟩
    · exact ⟨n8, fun v hv ↦ by cases hv⟩
    · exact ⟨n8, fun v hv ↦ by cases hv⟩
    · exact ⟨n8, fun v hv ↦ by cases hv⟩
    · exact ⟨hro, fun v hv ↦ by rw [List.mem_singleton.1 hv]; exact hck⟩
    · exact ⟨n8, fun v hv ↦ by cases hv⟩

end

#guard_axioms outAt_of
#guard_axioms heap_of
#guard_axioms fix_of
#guard_axioms outRows_of

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
