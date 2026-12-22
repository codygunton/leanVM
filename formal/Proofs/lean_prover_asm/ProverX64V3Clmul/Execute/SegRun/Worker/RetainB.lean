module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainOwn
public import ProverX64V3Clmul.Execute.SegRun.Worker.RetainStep

/-!
# The segment worker (x86-64): loop B (nodes 19 to 24)

The `retain` loop of the first segment (`LoopB`, `cc = 0`), whose own cells `retain` leaves:

- `eraseB_step` (node 22): `erase`'s group loads, to the control byte's store (`delB`) with the
  byte and the `growth_left` after (`RtDel`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable ctrlLen)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock Within)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

/-! ## The iterator's bucket under new ghosts -/

section
variable {t0 : RawTable Nat Cell} {g g' : Nat → BitVec 64}

theorem RtCur.congr {G j0 v j : Nat} (h : RtCur t0 g G j0 v j) (h79 : g' 79 = g 79) :
    RtCur t0 g' G j0 v j :=
  { h with g79 := h79.trans h.g79 }

theorem RtErase.congr {i : Nat} (h : RtErase t0 g i) (h88 : g' 88 = g 88) (h89 : g' 89 = g 89) :
    RtErase t0 g' i :=
  { h with idx := h88.trans h.idx, before := h89.trans h.before }

end

/-- `beforeOf` is a bucket. -/
theorem beforeOf_le (m i : Nat) : RawTable.beforeOf m i ≤ m := by
  unfold RawTable.beforeOf
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **`erase`'s group loads** (node 22): the group before bucket `i` (region 16) and the group at
it (17) give the byte `erase` writes (ghost 92) and the `growth_left` after (93), to the control
byte's store (`delB`). -/
theorem eraseB_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 22) eraseB (LoopB (PrE c)) g st) :
    Goal k c 22 g st := by
  obtain ⟨⟨cc, cb, sb, t0, G, j0, v, j, hR, hcur, her⟩, h26⟩ := hA.p
  set E := eraseB.envAt k g st.data with hE
  have h0 := region0 (B := eraseB) rfl hA
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨hlo, hhi, hg, -, σ', bl, hmid⟩ := hR.seg
  obtain ⟨-, hbm, hnw, hlt63⟩ := blk_live hmid hR.seeds.blk (hR.iter.items_ne hR.rep)
  obtain ⟨b1, b2, -⟩ := Args.blk_bounds hnw
  obtain ⟨hil, -⟩ := of_mem_fullList (List.mem_of_getElem? hcur.nth)
  have hmv : (retainTo t0 v).mask = t0.mask := (retainTo_rep hR.rep v).2.2.2
  have hbef := beforeOf_le t0.mask (16 * G + j)
  have hheap : ∀ a, InRange (cellTableBlock (g 61) t0.mask).1 (cellTableBlock (g 61) t0.mask).2 a →
      c.fr.Heapish a := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_addr ha
    exact hmid.rt.heapish (List.mem_append_left _ hbm) j hj
  -- the two groups' windows, at the control bytes
  have hb16 : E.base 16 = g 61 + BitVec.ofNat 64 (RawTable.beforeOf t0.mask (16 * G + j)) := by
    have := hA.m.aliases (.bin .add .W64 (.var 61) (.var 89)) 16 0 rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this, show E.vars 89 = g 89 from rfl, her.before]
    rfl
  have hb17 : E.base 17 = g 61 + BitVec.ofNat 64 (16 * G + j) := by
    have := hA.m.aliases (.bin .add .W64 (.var 61) (.var 88)) 17 0 rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this, show E.vars 88 = g 88 from rfl, her.idx]
    rfl
  have hc16 : CtrlAt E 16 (retainTo t0 v) (RawTable.beforeOf (retainTo t0 v).mask (16 * G + j)) :=
    ctrlAt_of (by rw [hmv]; exact hb16) hR.body (by simp only [ctrlLen, hmv]; omega)
      fun _ _ ↦ rfl
  have hc17 : CtrlAt E 17 (retainTo t0 v) (16 * G + j) :=
    ctrlAt_of hb17 hR.body (by simp only [ctrlLen, hmv]; omega) fun _ _ ↦ rfl
  have hsrc : ∀ r, 16 ≤ r → ∀ b n, (eraseB.regions g)[r]? = some (b, n) →
      Within b n (cellTableBlock (g 61) t0.mask) := fun r hr b n hb ↦ by
    have hlt := regions_lt16 (B := eraseB) rfl hb
    simp only [List.length_cons, List.length_nil] at hlt
    rcases (by omega : r = 16 ∨ r = 17) with rfl | rfl
    · have h : (eraseB.regions g)[16]? = some (g 94, 16) := by rw [Cut.regions_get]; rfl
      rw [h, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [show g 94 = E.base 16 from (Env.base_eq h).symm, hb16]
      exact Args.blk_ctrl hnw (by omega) (by decide)
    · have h : (eraseB.regions g)[17]? = some (g 95, 16) := by rw [Cut.regions_get]; rfl
      rw [h, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [show g 95 = E.base 17 from (Env.base_eq h).symm, hb17]
      exact Args.blk_ctrl hnw (by omega) (by decide)
  refine At2.walk hp hA wEraseB ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hm : Match E wEraseB.S0 st1.data := hm
  have hpc : st1.pc = Host.addrOf (k + delB.i) := hpc
  set g' := gOf (σOf eraseB delB wEraseB.S0) E with hg'
  have hid : ∀ j ∈ rtIdx ++ [26, 79, 88, 89], g' j = g j := fun j hj ↦
    gOf_id sig_eBdB (Option.isNone_iff_eq_none.mp
      (List.all_eq_true.mp (show (rtIdx ++ [26, 79, 88, 89]).all
        (fun j ↦ (σED.lookup j).isNone) = true by decide) j hj))
  have hid' : ∀ j ∈ rtIdx, g' j = g j := fun j hj ↦ hid j (List.mem_append_left _ hj)
  have hR1 := Rt.leaf he hR hid' (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf wr_eBS0) hm.df
  -- the byte `erase` writes and the `growth_left` after
  have hdel : RtDel t0 g' v (16 * G + j) := by
    refine ⟨?_, ?_⟩
    · rw [hg', gOf_ch sig_eBdB (show σED.lookup 92 = some (ctrlS 16 17) from rfl)]
      exact ctrl_eval hc16 hc17
    · rw [hg', gOf_ch sig_eBdB (show σED.lookup 93 = some (growS 16 17 (.var 71)) from rfl),
        grow_eval _ hc16 hc17]
      have h71 : (g 71).toNat = (retainTo t0 v).growth := hR.iter.growth
      obtain ⟨⟨m', hr'⟩, -⟩ := retainTo_rep hR.rep v
      have hgl := (growth_items_le hr').1
      rw [hmv] at hgl
      simp only [Sym.eval, RawTable.erase]
      cases (retainTo t0 v).eraseDel (16 * G + j)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [BitVec.toNat_add, show E.vars 71 = g 71 from rfl, h71]
        simp only [BitVec.toNat_ofNat]
        omega
      · exact h71
  have hbg' : BaseG c g' := hbg.keep fun j hj ↦ hid' j (by
    simp only [rtIdx, List.mem_append]; exact .inl hj)
  obtain ⟨-, -, hg1, -, σ1, bl1, hmid1⟩ := hR1.seg
  have h61 : g' 61 = g 61 := hid' 61 (by decide)
  have e96 : g' 96 = g 61 + BitVec.ofNat 64 (16 * G + j) := by
    rw [hg', gOf_ch sig_eBdB
      (show σED.lookup 96 = some (.bin .add .W64 (.var 61) (.var 88)) from rfl)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.vars 88 = g 88 from rfl, her.idx]
    rfl
  have h16 : (delB.regions g')[16]? = some (g' 96, 1) := by rw [Cut.regions_get]; rfl
  have hB : At2 k c.m0 frameSize c.Out (heap c 23) delB (LoopB (PrD c)) g' st1 := by
    refine rt_next (winB := [(96, 1)]) (al := [(.bin .add .W64 (.var 61) (.var 88), 16, 0)])
      (bd := []) rfl rfl rfl rfl rfl hA hm hpc edge_eBdB hg1 hR1.pred
      (fresh_blk he rfl hbg' hg1 hhi hmid1.rt hbm
        (fun p hp ↦ by
          rw [List.mem_singleton] at hp
          subst hp
          refine ⟨by decide, ?_⟩
          show Within (g' 96) 1 _
          rw [e96]
          exact Args.blk_ctrl hnw (by omega) (by decide))
        (fun t ht ↦ by
          simp only [List.length_cons, List.length_nil] at ht
          obtain rfl : t = 0 := by omega
          decide)
        fun _ _ _ ↦ rfl)
      (fun q hq ↦ ?_) (fun _ h ↦ nomatch h) hnw hsrc hheap
      ⟨⟨cc, cb, sb, t0, G, j0, v, j, hR1, hcur.congr (hid 79 (by decide)),
        her.congr (hid 88 (by decide)) (hid 89 (by decide)), hdel⟩,
        (hid 26 (by decide)).trans h26⟩
    rw [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 61) (g' 88) =
      (delB.envAt k g' st1.data).base 16 + BitVec.ofInt 64 0
    rw [Env.base_eq h16, e96, h61, hid 88 (by decide), her.idx,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  have h26' : g' 26 = g 26 := hid 26 (by simp)
  have hin : inner 23 g' < inner 22 g := by
    rw [(inner_B g').2.2.2.1, (inner_B g).2.2.1, hid 72 (by simp [rtIdx])]
    exact Nat.add_lt_add_left (by norm_num) _
  exact .done _ (.inr ⟨23, g', hB, μ_inner (by decide) (by decide) (by decide) (by decide)
    (by simp [phOf]) h26' hin⟩)

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
