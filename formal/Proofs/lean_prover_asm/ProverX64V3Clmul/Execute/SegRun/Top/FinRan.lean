module

public import ProverX64V3Clmul.Execute.SegRun.Top.FinOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Held
public import ProverAsm.Runtime.FixupsUnique
import ProverAsm.Heavy

/-!
# The model's dispatch at the cut `AtFin` (x86-64)

`RanAt`: what the model's run of the segments and their merge say of the memory where `finish` starts, for the cut's own outputs and fixups (`FinCut`).
`AtFin.ran` gives it: the fixups' list is one, whichever segment it is read by (`SegFixupsAt.list_unique`), and an output's blocks are those that its drop
frees (`runVec2Free`), whatever their order.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Segment RunSegs mergeAll segMachine segmentCount)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Execute.SegRun (mergedSeg mergeMems OutAt OutHdrs OutRowsRan slot)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr)
open ProverX64V3Clmul.Pool.FinishCall (live_eq inRange_first outA)
open ProverX64V3Clmul.Trace.Append (Tbl)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **Segment `k` as its merged output holds it**: the merge's overlay (`mergedSeg`). -/
noncomputable def outSeg [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n : Nat) (s' : WalkState GPow) (gs : List SegOut) (k : Nat) (g : SegOut) :
    Segment :=
  mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs).getD k s'.1) g (Nat.beq (k + 1) gs.length)

/-- **The model where `finish` starts**: the segments' runs from `yp` to `s'` and the outputs `gs`, their merge `w`; output `k` of the `L` from `base` holds
`gs[k]` with its merged overlay, its fixups `fx k`, and its walk's rows; the objects hold `w` with the steps `es`; the function's blocks by name. -/
structure RanAt [Host] (c : Ctx) (yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (bl own : List Region) (σ : RtState)
    (tb : Option GPowHdr) (d : DataMem) (base : BitVec 64) (L : Nat) (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)) (s' : WalkState GPow)
    (gs : List SegOut) (w : WalkState GPow) : Prop where
  run : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))
  len : gs.length = segmentCount n c.threads
  len' : gs.length = L
  pos : 0 < gs.length
  merged : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w
  objs : ObjsHeld c σ tb d w es bl
  fixed : ∀ (k : Nat) (g : SegOut), gs[k]? = some g → (∃ x : OutHdrs, OutAt d (slot base k) x (g.1, outSeg c p n s' gs k g, g.2.2)) ∧
    (∃ bs, c.KS.Heap d (slot base k) (slot base k + 288#64) (slot base k + 560#64) g.1 (outSeg c p n s' gs k g) g.2.2 bs) ∧
    ∃ fp ctrl t cp nch addr, SegFixupsAt d (slot base k) (outSeg c p n s' gs k g) fp ctrl t cp nch addr (fx k)
  rows : ∀ k < L, ∃ bs, Disjoint bs ∧ OutRowsRan c.plan yp p (Pass.bs n c.threads) k (slot base k) bs d
  held : ∃ h buf, OwnHeld c yp own (fun b ↦ ∃ i < L, b ∈ obl i) h buf d ∧ h.ob = base ∧ h.cap = L

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {m : Nat} {es' : List Emit} {bl own : List Region}
  {σ : RtState} {tb : Option GPowHdr} {st : MachineState} {P : PoolPlace} {l : Nat → BitVec 64 × Nat} {obl : Nat → List Region}
  {fx : Nat → List (BitVec 64 × Nat)} {sb : BitVec 64 → Prop} {z : StackParts} {rh : List RowsHdr} {Nr : Tbl → Nat} {hk : VecHdr} {nk : Nat}
  {hc hl : Nat → VecHdr} {X : Nat → Tbl → RowsHdr} {N : Nat → Tbl → Nat} {pcs : Nat} {n : Nat → Nat} {hd : Nat → List Region}

/-- **`RanAt` from `AtFin`**, for the outputs' blocks and the fixups of the cut. -/
theorem AtFin.ran (h : AtFin c s t yp p m es' bl own σ tb st)
    (K : FinCut c P σ l st.data.dmem bl own tb obl fx sb z rh Nr hk nk hc hl X N pcs n hd) :
    ∃ s' gs w, RanAt c yp p m (c.es0 ++ es') bl own σ tb st.data.dmem (ptrAt st.data.dmem (c.R + 24#64)) (wordOf st.data.dmem (c.R + 16#64) 8) obl fx
      s' gs w := by
  obtain ⟨s', gs, w, ob, obl0, hrun, hlen, hpos, hm, hobj, hout, harr, hobl, h24, -, h16, -⟩ := h.model
  have so := h.base.sofar
  have ownL := h.ownLive
  generalize st.data.dmem = d at *
  obtain rfl := ptrAt_eq h24
  have eL : wordOf d (c.R + 16#64) 8 = gs.length := h16.2
  -- an output's blocks are those of its drop
  have mem : ∀ k < gs.length, ∀ b, b ∈ obl k ↔ b ∈ obl0 k := fun k hk ↦ by
    obtain ⟨_, _, _, _, H⟩ : ∃ ro r g ks, SegWalk.Kit.HeapAt ro d (outA (ptrAt d (c.R + 24#64)) k) (outA (ptrAt d (c.R + 24#64)) k + 288#64)
      (outA (ptrAt d (c.R + 24#64)) k + 560#64) r g ks (obl0 k) := ⟨_, _, _, _, (hout k gs[k] (List.getElem?_eq_getElem hk)).2.1⟩
    obtain ⟨b1, _, _, _, _, _, _, hp, hO⟩ := outLay_of_heap H
    have e : (obl k).map (·.1) = b1.map (·.1) := (K.lay.out k (eL ▸ hk)).free.trans hO.free.symm
    have l1 : ∀ b ∈ obl k, b ∈ σ.live := fun b hb ↦ K.lay.live_own (K.lay.obl_own (eL ▸ hk) hb)
    have l2 : ∀ b ∈ b1, b ∈ σ.live := fun b hb ↦ (ownL b (hobl.sub k hk (hp.mem_iff.1 hb))).1
    have one : ∀ {b b' : Region}, b ∈ σ.live → b' ∈ σ.live → b'.1 = b.1 → b = b' := fun {b b'} h1 h2 e ↦
      live_eq so.apart h1 h2 (inRange_first (so.apart.2.2 b h1).2.2.2.2.1) (e ▸ inRange_first (so.apart.2.2 b' h2).2.2.2.2.1)
    refine fun b ↦ ⟨fun hb ↦ hp.mem_iff.1 ?_, fun hb ↦ ?_⟩
    · have := List.mem_map_of_mem (f := (·.1)) hb
      rw [e] at this
      obtain ⟨b', hb', e'⟩ := List.mem_map.1 this
      exact one (l1 b hb) (l2 b' hb') e' ▸ hb'
    · have hb := hp.mem_iff.2 hb
      have := List.mem_map_of_mem (f := (·.1)) hb
      rw [← e] at this
      obtain ⟨b', hb', e'⟩ := List.mem_map.1 this
      exact one (l2 b hb) (l1 b' hb') e' ▸ hb'
  refine ⟨s', gs, w,
    { run := hrun, len := hlen, len' := eL.symm, pos := hpos, merged := hm, objs := hobj
      fixed := fun k g hg ↦ ?_
      rows := fun k hk ↦ ⟨obl0 k, ?_, hobl.rows k (eL ▸ hk)⟩
      held := ?_ }⟩
  · have hk : k < gs.length := (List.getElem?_eq_some_iff.1 hg).1
    obtain ⟨hx, hH, fx', fp, ctrl, tt, cp, nch, addr, hS⟩ := hout k g hg
    obtain ⟨_, _, _, _, _, _, _, hS0, -⟩ := K.parts.outs.segs k (eL ▸ hk)
    refine ⟨hx, ⟨_, hH⟩, fp, ctrl, tt, cp, nch, addr, ?_⟩
    rw [hS0.list_unique hS]
    exact hS
  · have hk : k < gs.length := eL ▸ hk
    exact ⟨fun b hb ↦ hobl.apart.1 b (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hb⟩),
      (List.pairwise_flatMap.1 hobl.apart.2).1 k (List.mem_range.2 hk)⟩
  · obtain ⟨h1, buf, hO, e1, e2⟩ := hobl.held
    refine ⟨h1, buf, ?_, e1, e2.trans eL.symm⟩
    have key : ∀ b, (∃ i < wordOf d (c.R + 16#64) 8, b ∈ obl i) ↔ ∃ i < gs.length, b ∈ obl0 i := fun b ↦
      ⟨fun ⟨i, hi, hb⟩ ↦ ⟨i, eL ▸ hi, (mem i (eL ▸ hi) b).1 hb⟩, fun ⟨i, hi, hb⟩ ↦ ⟨i, eL ▸ hi, (mem i hi b).2 hb⟩⟩
    exact hO.sub (fun b ↦ (hO.mem b).trans (or_congr_right (key b).symm)) fun b hb ↦ hO.off b ((key b).1 hb)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.ran
