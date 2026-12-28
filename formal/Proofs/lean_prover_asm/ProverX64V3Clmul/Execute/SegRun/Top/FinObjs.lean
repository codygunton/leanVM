module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinHeld
public import ProverX64V3Clmul.Execute.SegRun.Top.FinSofar
public import ProverX64V3Clmul.Execute.SegRun.Top.AgreeObjs
import ProverAsm.Heavy

/-!
# The objects after `finish` (x86-64)

Which bytes and blocks of the call stay across `finish` (`FinCut.obj_byte`, `FinCut.stay_byte`, `FinCut.stay_live`, `FinCut.own_byte`), and the objects at the end
of the outputs' drops (`FinCut.objs_end`): the `Mem`, the streams and the run's other words as where `finish` starts, each pc's count the total, the `RowSet` and the
steps as `FinHeld` says.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverAsm.Model.Trace (Emit CountRow)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (RhAligned RunAt)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowSetAt rowSetBlocks MemHdrs memFoot links_words lanesBytes EmptyGroupOk)
open ProverX64V3Clmul.Pool.FinishCall (FinG outA live_eq live_mapped inRange_first)
open ProverX64V3Clmul.Trace.Append (Tbl InLive not_own_of_live)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)

@[expose] public section

/-- **`ObjsHeld` with its headers named**: the `Mem`'s `hm`, the streams' `hs` and entries `ent`, the counts' `hc` of `pcs` words, the `RowSet`'s shape `rh`,
the steps' `hk`. -/
structure ObjsParts [Host] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) (w : WalkState GPow) (es : List Emit) (bl : List Region)
    (hm : MemHdrs) (hs : VecHdr) (ent : Nat → BitVec 64 × Nat) (hc : VecHdr) (pcs : Nat) (rh : List RowsHdr) (hk : VecHdr) : Prop where
  mem : WalkMem.MemHeld σ d c.ma hm (gless w.1) tb
  run : RunAt d c.ra hs ent hc pcs w.2.1
  strs : ∀ i (hi : i < w.2.1.streams.size), c.K.Entries d (ent i) w.2.1.streams[i] ∧
    SegWalk.StreamNameIn c.K.reads d (hs.ptr + BitVec.ofNat 64 (40 * i))
  prof : WordAt d (c.ra + 240#64) 8 (2 ^ 64 - 1)
  set : RowSetAt d (c.ra + 48#64) rh
  steps : VecHdrAt d c.la hk w.2.2.size
  held : c.K.Held d (c.ra + 48#64) c.la es w.2.2 (rowSetBlocks rh ++ hk.block lanesBytes)
  blE : bl = hm.blocks (gless w.1) ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk.block lanesBytes
  group : EmptyGroupOk σ d c.ma
    (((rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame), c.S + segRunFrame + 8) :: σ.live) ++ objRegions c)
  al : RhAligned rh
  form : WalkMem.VecsForm hc hk

/-- **What `finish` takes of the call's environment**, at its start. INPUT facts, none stated by a theorem of this base, with the producer of each:
- `env`: the environment may write what the pool writes, and none of it is `TABLE`'s, read by the environment or read-only: the environment's instance for
  the prover's pool (`topoEnv W`, the set `W` fixed at the entry), as for each dispatch of the call;
- `kit`: the workers' kit's data are read-only bytes: the composition that fixes `c.KS`, as for `RunEnv.kitSafe`;
- `group`: the links' static empty group, if used, is none of the pool's bytes: the entry, where that group is hashbrown's constant. -/
structure FinInput [Host] (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (tb : Option GPowHdr) (d : DataMem) : Prop where
  env : EnvOk c (PoolB (site c P σ l d)) tb d
  kit : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → RoByte c q
  group : ∀ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat → WordAt d (c.ma + 704#64) 8 0 → ∀ q, InRange ctrl 16 q →
    ¬ PoolB (site c P σ l d) q

end

public section

theorem ObjsHeld.parts [Host] {c : Ctx} {σ : RtState} {tb : Option GPowHdr} {d : DataMem} {w : WalkState GPow} {es : List Emit} {bl : List Region}
    (h : ObjsHeld c σ tb d w es bl) : ∃ hm hs ent hc pcs rh hk, ObjsParts c σ tb d w es bl hm hs ent hc pcs rh hk :=
  let ⟨hm, hs, ent, hc, pcs, rh, hk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  ⟨hm, hs, ent, hc, pcs, rh, hk, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩

/-- **The run after `finish`**, in memory `d'`: its words but the counts as in `d`, each count the total. -/
theorem runAt_finish {d d' : DataMem} {a : BitVec 64} {hs hc : VecHdr} {ent : Nat → BitVec 64 × Nat} {pcs : Nat}
    {w : WalkState GPow} {gs : List SegOut} (h : RunAt d a hs ent hc pcs w.2.1)
    (hra : ∀ i < 288, (i < 48 ∨ 240 ≤ i) → d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hst : ∀ i < w.2.1.streams.size, SegWalk.AgreeAt d d' (hs.ptr + BitVec.ofNat 64 (40 * i)) 40)
    (hcn : ∀ i < pcs, WordAt d' (hc.ptr + BitVec.ofNat 64 (4 * i)) 4
      (w.2.1.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum)) :
    RunAt d' a hs ent hc pcs (segFinish w gs).2.1 := by
  have hof : ∀ o k, o + k ≤ 288 → (o + k ≤ 48 ∨ 240 ≤ o) → SegWalk.AgreeAt d d' (a + BitVec.ofNat 64 o) k :=
    fun o k h1 h2 i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hra _ (by omega) (by omega)
  have h0 : SegWalk.AgreeAt d d' a 24 := fun i hi ↦ hra i (by omega) (by omega)
  exact
    { pc := WordAt.of_agree h.pc (hof 272 4 (by decide) (by decide))
      fp := WordAt.of_agree h.fp (hof 276 4 (by decide) (by decide))
      nextFree := WordAt.of_agree h.nextFree (hof 280 4 (by decide) (by decide))
      steps := WordAt.of_agree h.steps (hof 264 8 (by decide) (by decide))
      streams := SegWalk.VecHdrAt.agree h.streams h0
      stream := fun i hi ↦ (h.stream i hi).agree (hst i hi)
      counts := SegWalk.VecHdrAt.agree h.counts (hof 24 24 (by decide) (by decide))
      count := hcn }

variable [Host] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own own' : List Region}
  {σ : RtState} {tb : Option GPowHdr} {P : PoolPlace} {l0 : Nat → BitVec 64 × Nat} {d : DataMem} {obl : Nat → List Region}
  {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat}
  {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat} {nn : Nat → Nat} {hd : Nat → List Region}
  {σ1 σ2 σ' σE : RtState} {l1 l2 l : Nat → BitVec 64 × Nat} {m1 m2 d1 dS d' : DataMem} {b pp : BitVec 64} {m : MachineData} {hh : VecHdr}
  {s' w : WalkState GPow} {gs : List SegOut} {rows : List CountRow} {rh' : List RowsHdr}

namespace FinCut

variable (K : FinCut c P σ l0 d bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs nn hd)
include K

/-! ## The bytes and the blocks that stay -/

/-- A quiet byte that no block but the call's holds is none that the pool writes. -/
theorem not_poolW {q : BitVec 64} (hQ : Quiet (Top.site c P σ l0 d) q) (hb : ∀ r ∈ σ.live, InRange r.1 r.2 q → r ∈ bl ++ own) :
    ¬ (finG c P σ l0 d obl fx z).PoolW q := by
  rintro (⟨hT, h | h | ⟨r, hr, h1, q', h2, h3⟩⟩ | ⟨i, hi, h⟩)
  · exact (hQ.1.pool hT).1 h
  · exact (hQ.1.pool hT).2 h
  · obtain ⟨a1, a2⟩ := (K.site.blk_quiet K.so (hb r hr h1) h2).1.pool hT
    exact h3.elim a1 a2
  · exact hQ.1.off.2.2 i hi h

variable (L : (finG c P σ l0 d obl fx z).FinLeft σE d')
include L

/-- **An object's byte stays**, but in `steps`' header and the `RowSet`'s. -/
theorem obj_byte {r : Region} (hr : r ∈ objRegions c) {q : BitVec 64} (hq : InRange r.1 r.2 q) (h1 : ¬ InRange c.la 24 q)
    (h2 : ¬ InRange (c.ra + 48#64) 192 q) : d'.get? q = d.get? q := by
  have hQ := K.site.objs q ⟨r, hr, hq⟩
  have hl := K.obj_live hr hq
  refine L.same q ?_
  rintro (h | h | h | h)
  · rcases K.mine h with (h | h) | (h | h | h) | ⟨b, hb, h⟩
    · exact hQ.1.off.1 h
    · exact not_none hQ.1.m h
    · exact h1 h
    · exact hQ.1.it h
    · exact h2 h
    · exact hl ⟨b, K.lay.live b (K.bs_own hb), h⟩
  · exact hQ.1.stk h
  · exact hl (K.pass_live h)
  · exact K.not_poolW hQ (fun r' hr' hin ↦ absurd ⟨r', hr', hin⟩ hl) h

/-- **A byte of a block of the call that `finish` neither gives back nor writes stays.** -/
theorem blk_byte {r : Region} (hr : r ∈ bl ++ own) (h1 : r ∉ (rowSetBlocks rh ++ hk.block 200) ++ (finG c P σ l0 d obl fx z).A.Bs)
    (h2 : ¬ PassKind (wordOf d (c.R + 16#64) 8) bl (ptrAt d (c.ra + 32#64)) rh hk hc X r) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    d'.get? q = d.get? q := by
  have hQ := K.site.blk_quiet K.so hr hq
  have hl := K.lay.live r hr
  refine L.same q ?_
  rintro (h | h | h | h)
  · rcases h with h | h | ⟨r', hr', h⟩
    · exact hQ.1.off.1 h
    · exact not_none hQ.1.m h
    · rcases K.rs0_blocks hr' with (rfl | rfl | rfl) | h3
      · exact K.obj_live (la_obj c) h ⟨r, hl, hq⟩
      · exact hQ.1.it h
      · exact K.obj_live (ra_obj c) (rows_ra h) ⟨r, hl, hq⟩
      · have h4 := K.lay.live r' (K.bs_own ((List.mem_append.1 h3).elim (fun h ↦ List.mem_append_left _ (K.lay.blMem r' h)) (List.mem_append_right _)))
        exact h1 (live_eq K.lay.la hl h4 hq h ▸ h3)
  · exact hQ.1.stk h
  · exact K.not_pass hl h2 hq h
  · exact K.not_poolW hQ (fun r' hr' hin ↦ live_eq K.lay.la hl hr' hq hin ▸ hr) h

/-- **A block of the call that `finish` does not give back is live.** -/
theorem blk_live {r : Region} (hr : r ∈ bl ++ own) (h1 : r ∉ (rowSetBlocks rh ++ hk.block 200) ++ (finG c P σ l0 d obl fx z).A.Bs) : r ∈ σE.live := by
  have hl := K.lay.live r hr
  have hq := inRange_first (K.lay.la.2.2 r hl).2.2.2.2.1
  refine L.live0 r hl fun h ↦ ?_
  rcases K.rs0_blocks h with (rfl | rfl | rfl) | h
  · exact K.obj_live (la_obj c) hq ⟨_, hl, hq⟩
  · exact K.site.image _ (.inr (.inl hq)) ⟨_, hl, hq⟩
  · exact K.obj_live (ra_obj c) (rows_ra hq) ⟨_, hl, hq⟩
  · exact h1 h

omit L in
/-- An object's block that is none of the `RowSet`'s and `steps`' is not given back. -/
theorem stay_not {r : Region} (hr : r ∈ bl) (h1 : r ∉ rowSetBlocks rh ++ hk.block 200) :
    r ∉ (rowSetBlocks rh ++ hk.block 200) ++ (finG c P σ l0 d obl fx z).A.Bs := fun h ↦
  (List.mem_append.1 h).elim h1 fun h ↦ K.lay.disj r hr (K.lay.own r h)

/-- An object's block that is none of the counts', the `RowSet`'s and `steps`' stays. -/
theorem stay_byte {r : Region} (hr : r ∈ bl) (h1 : r ∉ rowSetBlocks rh ++ hk.block 200) (h2 : r.1 ≠ ptrAt d (c.ra + 32#64)) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : d'.get? q = d.get? q := by
  refine K.blk_byte L (List.mem_append_left _ hr) (K.stay_not hr h1) ?_ hq
  rintro (⟨k, hk', h⟩ | ⟨k, hk', h⟩ | ⟨h, -⟩)
  · exact K.lay.disj r hr (K.lay.obl_own hk' ((K.lay.kinds hk').1 _ (.inr (.inl h))))
  · exact K.lay.disj r hr (K.lay.obl_own hk' ((K.lay.kinds hk').1 _ (.inl h)))
  · exact h2 h

/-- **A block of the function that no output owns stays**, but the outputs' array. -/
theorem own_byte {r : Region} (hr : r ∈ own) (h1 : r ∉ (finG c P σ l0 d obl fx z).A.Bs) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    d'.get? q = d.get? q := by
  refine K.blk_byte L (List.mem_append_right _ hr) (fun h ↦ (List.mem_append.1 h).elim (fun h ↦ K.lay.disj r (K.lay.blMem r h) hr) h1) ?_ hq
  have out : ∀ {k}, k < wordOf d (c.R + 16#64) 8 → r ∈ obl k → False := fun hk' h ↦
    h1 (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, List.mem_range.2 hk', h⟩))
  rintro (⟨k, hk', h⟩ | ⟨k, hk', h⟩ | ⟨-, h, -⟩)
  · exact out hk' ((K.lay.kinds hk').1 _ (.inr (.inl h)))
  · exact out hk' ((K.lay.kinds hk').1 _ (.inl h))
  · exact K.lay.disj r h hr

omit K in
/-- **A word of the frame that stays.** -/
theorem frame_word {o k v : Nat} (ho : ∀ i < k, Pool.FinishCall.FinKept (o + i) ∧ ¬ (16 ≤ o + i ∧ o + i < 24))
    (h : WordAt d (c.R + BitVec.ofNat 64 o) k v) : WordAt d' (c.R + BitVec.ofNat 64 o) k v := h.of_agree fun i hi ↦ by
  rw [← ad_add]
  exact L.frame (o + i) (ho i hi).1 (ho i hi).2

omit L in
/-- **The run's counts at the end**: the totals. -/
theorem count_end (E : FinEndAt c (finG c P σ l0 d obl fx z) sb obl σ1 l1 m1 σ2 l2 m2 b σ' pp m d1 dS hh σE l d')
    (R : RanAt c yp p n es bl own σ tb d (ptrAt d (c.R + 24#64)) (wordOf d (c.R + 16#64) 8) obl fx s' gs w)
    (hw : ∀ i < pcs, wordOf d (ptrAt d (c.ra + 32#64) + BitVec.ofNat 64 (4 * i)) 4 = w.2.1.bytecodeCount i ∧
      ∀ k < gs.length, wordOf d ((finG c P σ l0 d obl fx z).A.op k + BitVec.ofNat 64 (4 * i)) 4 = (gs.map (·.1.bytecodeCount i)).getD k 0)
    (hlt : ∀ i, w.2.1.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum < 2 ^ 32) {i : Nat} (hi : i < pcs) :
    WordAt d' (ptrAt d (c.ra + 32#64) + BitVec.ofNat 64 (4 * i)) 4 (w.2.1.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum) := by
  obtain ⟨m0, h1, h2, h3, h4⟩ := K.tot
  have hsf : (ptrAt d (c.ra + 32#64), m0) ∉ rowSetBlocks rh ++ hk.block 200 := fun h ↦ (List.mem_append.1 h).elim h3 h4
  have e0 : (finG c P σ l0 d obl fx z).h0 = hk := hdrAt_vec K.lay.steps
  have hbl := List.mem_append_left own h1
  have hl := K.lay.live _ hbl
  have h64 : m0 < 2 ^ 64 := by have := (K.lay.la.2.2 _ hl).2.2.2.1; dsimp only at this; omega
  have hn : ∀ i < c.threads, (ptrAt d (c.ra + 32#64), m0) ≠ lineBlock (l0 i) := fun i hi e ↦ K.site.blks _ hbl (.inl ⟨i, hi, e⟩)
  have hF := E.here.foreign_still E.lines hl (e0.symm ▸ h4) (fun h ↦ h3 (sf_blk E.pre.rows K.parts.rows h)) hn
    fun _ q hq ↦ FinG.Still.hole (K.site.blk_quiet K.so hbl hq).1
  have hD := E.here.not_dropped E.fix E.cnt E.heap.hole hl (fun h ↦ by
    have hq := inRange_first (K.lay.la.2.2 _ hl).2.2.2.2.1
    have key : ∀ {r : Region}, (ptrAt d (c.ra + 32#64), m0) = r → InRange r.1 r.2 (ptrAt d (c.ra + 32#64)) := fun e ↦ e ▸ hq
    rcases K.rs0_blocks h with (h | h | h) | h
    · have h := key h
      exact K.obj_live (la_obj c) h ⟨_, hl, hq⟩
    · have h := key h
      exact K.site.image _ (.inr (.inl h)) ⟨_, hl, hq⟩
    · have h := key h
      exact K.obj_live (ra_obj c) (rows_ra h) ⟨_, hl, hq⟩
    · exact K.stay_not h1 hsf h) hn
  have hin : ∀ j < 4, InRange (ptrAt d (c.ra + 32#64)) m0 (ptrAt d (c.ra + 32#64) + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [← ad_add]
    exact inRange_ofLt (by omega)
  have key : WordAt m.dmem (ptrAt d (c.ra + 32#64) + BitVec.ofNat 64 (4 * i)) 4 ((wordOf d (ptrAt d (c.ra + 32#64) + BitVec.ofNat 64 (4 * i)) 4 +
      ((List.range (wordOf d (c.R + 16#64) 8)).map fun k ↦ wordOf d ((finG c P σ l0 d obl fx z).A.op k + BitVec.ofNat 64 (4 * i)) 4).sum) % 2 ^ 32) :=
    E.here.tot_at E.heap.hole E.ent.hole (FinG.FixPre.hole E.fixP) (FinG.CntPre.hole E.cntP) E.fix E.cnt (n := m0)
      (fun q hq ↦ FinG.Firm.hole (K.firm_blk hbl h4 hq)) h64 (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_eq K.psize)) h2)
      (Nat.lt_of_lt_of_eq hi K.psize.symm)
  obtain ⟨w0, wk⟩ := hw i hi
  have e : (List.range (wordOf d (c.R + 16#64) 8)).map (fun k ↦ wordOf d ((finG c P σ l0 d obl fx z).A.op k + BitVec.ofNat 64 (4 * i)) 4) =
      (List.range (wordOf d (c.R + 16#64) 8)).map fun j ↦ (gs.map (·.1.bytecodeCount i)).getD j 0 :=
    List.map_congr_left fun j hj ↦ wk j (R.len' ▸ List.mem_range.1 hj)
  have e2 : wordOf d (c.R + 16#64) 8 = (gs.map (·.1.bytecodeCount i)).length := by rw [List.length_map, R.len']
  rw [w0, e, e2, take_sum _ (Nat.le_refl _), List.take_length, Nat.mod_eq_of_lt (hlt i)] at key
  exact key.of_agree fun j hj ↦ (E.left.foreign _ hF hD).2 _ (hin j hj)

/-! ## The objects -/

/-- **The objects after `finish`**, for the function's blocks `own'` at the end. -/
theorem objs_end (I : FinInput c P σ l0 tb d) (hLy : Layout c) (hrt : RtAt c.rt σE d') {hm : MemHdrs} {hs hc0 : VecHdr} {ent : Nat → BitVec 64 × Nat}
    (O : ObjsParts c σ tb d w es bl hm hs ent hc0 pcs rh hk) (hn : bl.Nodup)
    (H : FinHeld c yp p n es σ rh hk d' σE s' gs w rows rh' hh)
    (h' : Sofar c σE (own' ++ (hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes)) tb d')
    (hcn : ∀ i < pcs, WordAt d' (ptrAt d (c.ra + 32#64) + BitVec.ofNat 64 (4 * i)) 4
      (w.2.1.bytecodeCount i + (gs.map (·.1.bytecodeCount i)).sum)) :
    ObjsHeld c σE tb d' (segFinish w gs) (es ++ rows.map (·.emit))
      (hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes) := by
  have so := K.so
  have hTb := (so.table c.tb0 K.pre.table.1).1
  have htb := K.table L I.env hTb
  have la : LiveApart σE d' := hrt.2.1
  -- the counts' `Vec`
  have ept : ptrAt d (c.ra + 32#64) = hc0.ptr := ptrAt_eq (by
    have e := O.run.counts.2.1
    rwa [show c.ra + 24#64 + 8#64 = c.ra + 32#64 by rw [BitVec.add_assoc]; rfl] at e)
  rw [ept] at hcn
  -- the objects' headers' bytes
  have hma : ∀ q, InRange c.ma WalkMem.memBytes q → d'.get? q = d.get? q := fun q hq ↦ by
    have hp := (List.pairwise_append.1 (List.pairwise_append.1 K.objs.2).1).1
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
    have nw : ∀ {r}, r ∈ objRegions c → NoWrap r.1 r.2 := fun hr ↦ K.objs.1 _ (List.mem_append_left _ (List.mem_append_left _ (.tail _ hr)))
    have mo : (c.ma, WalkMem.memBytes) ∈ objRegions c := by simp [objRegions]
    exact K.obj_byte L mo hq (fun h ↦ not_inRange_of_apart hp.2.2.1.2 (nw mo) (nw (la_obj c)) h hq)
      fun h ↦ not_inRange_of_apart hp.2.2.1.1 (nw mo) (nw (ra_obj c)) (rows_ra h) hq
  have hra : ∀ i < 288, (i < 48 ∨ 240 ≤ i) → d'.get? (c.ra + BitVec.ofNat 64 i) = d.get? (c.ra + BitVec.ofNat 64 i) := fun i h1 h2 ↦ by
    have hq : InRange c.ra SegRun.runBytes (c.ra + BitVec.ofNat 64 i) := inRange_ofLt h1
    refine K.obj_byte L (ra_obj c) hq (K.ra_la hq) fun hin ↦ ?_
    have hw := K.lay.raNw
    have hw : c.ra.toNat + 288 ≤ 2 ^ 64 := hw
    have e1 : (c.ra + 48#64).toNat = c.ra.toNat + 48 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at hin
    omega
  -- the blocks that stay
  rw [O.blE, List.append_assoc] at hn
  obtain ⟨-, -, hd1⟩ := List.nodup_append.1 hn
  obtain ⟨hn2, -, -⟩ := List.nodup_append.1 hn
  have stay : ∀ r ∈ hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4, r ∈ bl ∧ r ∉ rowSetBlocks rh ++ hk.block 200 := fun r hr ↦
    ⟨by rw [O.blE, List.append_assoc]; exact List.mem_append_left _ hr, fun h ↦ hd1 r hr r h rfl⟩
  have pcs0 : hc0.cap ≠ 0 := fun h0 ↦ by
    have h1 := O.run.counts.2.2.2
    rw [h0] at h1
    exact absurd (Nat.lt_of_lt_of_le K.lay.pcs0 h1) (Nat.not_lt_zero _)
  have hblk : ∀ r ∈ hm.blocks (gless w.1) ++ hs.block 40, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q := fun r hr q hq ↦ by
    obtain ⟨h1, h2⟩ := stay r (List.mem_append_left _ hr)
    refine K.stay_byte L h1 h2 (fun e ↦ ?_) hq
    have hcB := mem_vecBlock hc0 4 pcs0
    have hcl := K.lay.live_bl (stay _ (List.mem_append_right _ hcB)).1
    have hrl := K.lay.live_bl h1
    have e' : r = (hc0.ptr, 4 * hc0.cap.toNat) := live_eq K.lay.la hrl hcl (inRange_first (K.lay.la.2.2 r hrl).2.2.2.2.1)
      (by rw [e, ept]; exact inRange_first (K.lay.la.2.2 _ hcl).2.2.2.2.1)
    exact (List.nodup_append.1 hn2).2.2 r hr _ hcB e'
  have wok : ∀ q, InRegions (objRegions c ++ (own' ++ (hm.blocks (gless w.1) ++ hs.block 40 ++ hc0.block 4 ++ rowSetBlocks rh' ++ hh.block lanesBytes))) q →
      ¬ σE.own q := fun q hq ↦ (h'.wOk q (.inr hq)).1
  -- the links' static group
  have hgrp : ∀ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat → WordAt d (c.ma + 704#64) 8 0 →
      ∀ q, InRange ctrl 16 q → d'.get? q = d.get? q ∧ ¬ σE.own q := fun ctrl hc1 hc2 q hq ↦ by
    obtain ⟨a1, a2, a3, -, a5⟩ := O.group ctrl hc1 hc2
    have hP := I.group ctrl hc1 hc2 q hq
    have dead : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun b hb h ↦
      not_inRange_both (a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ hb))) a1 (K.lay.la.2.2 b hb).2.1 hq h
    have obj : ∀ r ∈ objRegions c, ¬ InRange r.1 r.2 q := fun r hr h ↦
      not_inRange_both (a5 _ (List.mem_append_right _ hr)) a1 (hLy.objs_noWrap r hr) hq h
    have hm : (d.get? q).isSome := by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      rw [a2 i (by simpa using hi)]
      rfl
    have nM : ¬ (finG c P σ l0 d obl fx z).Mine q := fun h ↦ by
      rcases K.mine h with (h | h) | (h | h | h) | ⟨b, hb, h⟩
      · exact a3 q ⟨_, List.mem_singleton_self _, hq⟩ h
      · exact not_none hm h
      · exact obj _ (la_obj c) h
      · exact hP (.inr (.inr h))
      · exact obj _ (ra_obj c) (rows_ra h)
      · exact dead b (K.lay.live b (K.bs_own hb)) h
    refine ⟨L.same q ?_, (L.off q nM).2.1⟩
    rintro (h | h | h | h)
    · exact nM h
    · have hs := (stk_iff c d q).1 h
      exact not_inRange_both (a5 _ (List.mem_append_left _ List.mem_cons_self)) a1 so.stack_noWrap hq hs
    · obtain ⟨b, hb, h⟩ := K.pass_live h
      exact dead b hb h
    · exact hP (K.poolW h)
  have hgr : hm.t.mask = 0 → ∀ q, InRange hm.ctrl 16 q → d'.get? q = d.get? q ∧ ¬ σE.own q := fun hz ↦ by
    obtain ⟨hl1, hl2⟩ := links_words O.mem.full
    rw [hz] at hl2
    exact hgrp hm.ctrl hl1 hl2
  have hfoot : ∀ q, memFoot c.ma hm (gless w.1) q → d'.get? q = d.get? q ∧ ¬ σE.own q := by
    rintro q (⟨r, hr, hin⟩ | ⟨hz, hin⟩)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hma q hin, wok q ⟨_, List.mem_append_left _ (by simp [objRegions]), hin⟩⟩
      · exact ⟨hblk r (List.mem_append_left _ hr) q hin, wok q ⟨r, by simp [hr], hin⟩⟩
    · exact hgr hz q hin
  have elanes : (segFinish w gs).2.2 = w.2.2 ++ newLanes gs := foldl_lanes gs w.2.2
  refine ⟨hm, hs, ent, hc0, pcs, rh', hh, ?_, ?_, ?_, ?_, H.set, ?_, ?_, rfl, ?_, H.al,
    O.form.1, H.stepsAl.elim (fun e ↦ e ▸ O.form.2) id⟩
  · -- the `Mem`
    refine O.mem.frame (fun q hq ↦ hq.elim (fun h1 ↦ (hfoot q h1).1) fun h1 ↦ L.same q (K.table_same I.env h1))
      (fun b hb ↦ K.blk_live L (List.mem_append_left _ (stay b (List.mem_append_left _ (List.mem_append_left _ hb))).1)
        (K.stay_not (stay b (List.mem_append_left _ (List.mem_append_left _ hb))).1 (stay b (List.mem_append_left _ (List.mem_append_left _ hb))).2))
      (fun g hg b hb ↦ table_live htb hg hb) (fun b hb hn q hin hq ↦ ?_) (G := σE.own) (fun _ ho ↦ .inr (.inr ho))
      fun q hq ↦ ⟨fun h1 ↦ (hfoot q h1).2 hq, fun h1 ↦ (table_good htb la h1).1 hq⟩
    exact not_inRange_both (h'.objsLive (c.ma, WalkMem.memBytes) (by simp [objRegions]) b hb)
      (hLy.objs_noWrap _ (by simp [objRegions])) (la.2.2 b hb).2.1 hq hin
  · refine runAt_finish O.run hra (fun i hi j hj ↦ ?_) hcn
    obtain ⟨r, hr, hin⟩ := vec_elem_in O.run.streams hi hj
    exact hblk r (List.mem_append_right _ hr) _ hin
  · -- the streams' entries and names
    refine fun i hi ↦ ⟨c.K.entries_frame d d' _ _ (O.strs i hi).1 fun q hq ↦ ?_, (O.strs i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ ?_⟩
    · exact ((h'.image q (.inr (.inl hq))).2.2).trans (so.image q (.inr (.inl hq))).2.2.symm
    · obtain ⟨r, hr, hin⟩ := vec_elem_in O.run.streams hi (show j < 40 by omega)
      exact hblk r (List.mem_append_right _ hr) _ hin
  · refine WordAt.of_agree O.prof fun i hi ↦ ?_
    have := hra (240 + i) (by omega) (by omega)
    rwa [ad_add] at this
  · rw [elanes]
    exact H.steps
  · rw [elanes]
    exact H.held
  · -- the links' static empty group
    intro ctrl h1 h2
    have back : ∀ {o v : Nat}, o + 8 ≤ 768 → WordAt d' (c.ma + BitVec.ofNat 64 o) 8 v → WordAt d (c.ma + BitVec.ofNat 64 o) 8 v := fun ho h ↦
      h.of_agree fun i hi ↦ by
        rw [← ad_add]
        exact (hma _ (inRange_ofLt (show _ < 768 by omega))).symm
    have h1' := back (o := 696) (by decide) h1
    have h2' := back (o := 704) (by decide) h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := O.group ctrl h1' h2'
    have hg := hgrp ctrl h1' h2'
    refine ⟨a1, fun i hi ↦ ?_, ?_, a4, fun r hr ↦ ?_⟩
    · rw [(hg _ (inRange_ofLt (by simpa using hi))).1]
      exact a2 i hi
    · rintro q ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      exact (hg q hin).2
    rcases List.mem_append.mp hr with hr | hr
    swap
    · exact a5 _ (List.mem_append_right _ hr)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact a5 _ (List.mem_append_left _ List.mem_cons_self)
    by_cases hx : r ∈ σ.live
    · exact a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ hx))
    -- a new block is made of memory that was free or given back, which holds no byte of the group
    refine apart_of_inRange (by decide) (la.2.2 r hr).2.2.2.2.1 fun q h3 h4 ↦ ?_
    have hs := ((K.handed L hrt hr hx).2.2 _ h4).1
    rw [addr_of_sub'] at hs
    rcases hs with h5 | h5 | ⟨b, hb, h5⟩
    · exact a3 q ⟨_, List.mem_singleton_self _, h3⟩ h5
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h3
      have := a2 i (by simpa using hi)
      have h5 : (d.get? (ctrl + BitVec.ofNat 64 i)).isNone := h5
      rw [this] at h5
      cases h5
    · have hbl := K.lay.live b (K.obs_own hb)
      exact not_inRange_both (a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ hbl))) a1 (K.lay.la.2.2 b hbl).2.1 h3 h5

end FinCut

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.runAt_finish
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.blk_byte
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.count_end
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.FinCut.objs_end
