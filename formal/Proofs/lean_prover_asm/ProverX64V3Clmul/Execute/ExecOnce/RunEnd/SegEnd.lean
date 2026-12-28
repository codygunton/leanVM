module

public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Spec
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OnceNone
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OncePost
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.RowsPart
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the return of the run to `ExecuteOncePost`, `Ok(true)`

- `HeldRows`: what the walk's kit says of the rows and the lanes, in the words of the `Execution`; `endObjs_of`: the objects at the
  run's end (`ObjsAt`) as `EndObjs`;
- **`run_post_ok`**: the run has returned `Ok(true)` (`OnceBack`, `ObjsAt`): `execute_once` returns with `ExecuteOncePost`, the slot holding
  the run `runExec` and the `Vec` the run's lanes;
- **`run_post_none`**: `segments::run` has returned `Ok(false)`: `execute_once` returns with `ExecuteOncePost`, the slot `Ok(None)`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs RowsHdr okBlocks rowSetBlocks lanesBytes runExec MemWalkKit ObjsAt RowSetHolds stepRows RowSetAt)
open ProverX64V3Clmul.Execute.SegRun (rowSetAt_unique)
open ProverAsm.Model.Execute (Mem Run)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)

@[expose] public section

/-- **What the kit `K` says of the rows and the lanes**: the `RowSet` holds the steps' rows, each field with its count, and the `Vec` the lane states, in the
blocks named. -/
def HeldRows (K : MemWalkKit) : Prop :=
  ∀ {d : DataMem} {rw la : BitVec 64} {es : List Emit} {ks : Array KeccakState} {hb : List Region}, K.Held d rw la es ks hb →
    ∃ (rh : List RowsHdr) (hk : VecHdr), hb = rowSetBlocks rh ++ hk.block lanesBytes ∧ RowSetHolds d rw rh (fun j ↦ stepRows j [] es) ∧
      VecHdrAt d la hk ks.size ∧ ∀ j (hj : j < ks.size) i (hi : i < 25),
        WordAt d (hk.ptr + BitVec.ofNat 64 (lanesBytes * j + 8 * i)) 8 ks[j][i].toNat

/-- The lanes of the run's end, as the model names them. -/
def lanesOf (ks : Array KeccakState) : ProverAsm.Model.Orch.Blocks := ⟨ks.toList⟩

end

public section

/-- A vector's header is read from its 24 bytes alone. -/
theorem vecHdrAt_unique {d : DataMem} {a : BitVec 64} {h h' : VecHdr} {n n' : Nat} (H : VecHdrAt d a h n) (H' : VecHdrAt d a h' n') : h = h' := by
  have e1 : h.cap = h'.cap := BitVec.eq_of_toNat_eq (H.1.2.symm.trans H'.1.2)
  have e2 : h.ptr = h'.ptr := BitVec.eq_of_toNat_eq (H.2.1.2.symm.trans H'.2.1.2)
  cases h; cases h'; simp_all

/-- The `RowSet` at the run's end, by its shape. -/
theorem EndObjs.rowsAt {c : Call} {d : DataMem} {hm : MemHdrs} {y : Mem GPow} {hs : VecHdr} {ent : Nat → BitVec 64 × Nat} {hc : VecHdr} {pcs : Nat}
    {r : Run} {rh : List RowsHdr} {es : List Emit} (h : EndObjs c d hm y hs ent hc pcs r rh es) : RowSetAt d (runA c + 48#64) rh :=
  ⟨h.rows.1, fun j hj ↦ by
    have hj6 : j < 6 := h.rows.1 ▸ hj
    have := (h.rows.2 j hj6).1
    rw [WalkMem.tableHdr_eq h.rows.1 hj6] at this
    exact ⟨_, this⟩⟩

/-- **The order of the drops** after `Ok(false)`. `rest`: the plan's blocks. -/
theorem failBlk_perm {hm : MemHdrs} {y : Mem GPow} {hs hc hk : VecHdr} {rh : List RowsHdr} {rest : List Region} {n1 n2 n3 : Nat} {g g0 : Nat → BitVec 64}
    (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (hg : ∀ j < 180, g0 j = g j) :
    ((hm.blocks y ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk.block lanesBytes) ++ rest).Perm
      (hs.block 40 ++ failBlk hm y hc rh g0 n1 n2 n3 (hk.block lanesBytes)) := by
  refine (List.Perm.append (((rowSetDrop_perm rh).symm.append_left _).append_right _) hrest).trans ?_
  unfold failBlk planBlk
  rw [hg 31 (by decide), hg 32 (by decide), hg 34 (by decide), hg 35 (by decide), hg 69 (by decide), hg 70 (by decide), ← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add, Multiset.coe_nil]
  abel

/-- **The objects at the run's end.** -/
theorem endObjs_of {K : MemWalkKit} (hK : HeldRows K) {c : Call} {d : DataMem} {z : Mem GPow × Run × Array KeccakState} {es : List Emit}
    {bl1 : List Region} (h : ObjsAt K d (memA c) (runA c) c.vec z es bl1) :
    ∃ (hm : MemHdrs) (hs : VecHdr) (ent : Nat → BitVec 64 × Nat) (hc : VecHdr) (pcs : Nat) (rh : List RowsHdr) (hk : VecHdr),
      EndObjs c d hm z.1 hs ent hc pcs z.2.1 rh es ∧
      bl1 = hm.blocks z.1 ++ hs.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk.block lanesBytes ∧
      VecHdrAt d c.vec hk z.2.2.size ∧ LanesAt d hk.ptr z.2.2.size (lanesOf z.2.2) := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, hR, -, hP, hRS, hV, hH, hbl, hF, hvf⟩ := h
  obtain ⟨rh', hk', hb, hRows, hV', hL⟩ := hK hH
  have ek := vecHdrAt_unique hV hV'
  have hRS' : RowSetAt d (runA c + 48#64) rh' := ⟨hRows.1, fun j hj ↦ by
    have hj6 : j < 6 := hRows.1 ▸ hj
    have := (hRows.2 j hj6).1
    rw [WalkMem.tableHdr_eq hRows.1 hj6] at this
    exact ⟨_, this⟩⟩
  have er := rowSetAt_unique hRS hRS'
  subst ek er
  refine ⟨hm, hs, ent, hc, pcs, rh, hk, ⟨hM, hR, hP, hRows, hF, hvf.1⟩, hbl, hV, by simp [lanesOf], hvf.2.1, hvf.2.2, fun x hx l hl ↦ ?_⟩
  have hx' : x < z.2.2.size := by simpa [lanesOf] using hx
  exact hL x hx' l hl

variable [Host] {V : ExecVocab} {Z R D : BitVec 64 → Prop} {σz σ r r' : RtState} {mz m : MachineData} {PR : ProgramRepr} {rt : Runtime} {So k : Nat}
  {H H1 H1' : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}
  {F rest bl1 : List Region} {n1 n2 n3 : Nat} {K : MemWalkKit} {z : Mem GPow × Run × Array KeccakState} {es : List Emit}
  {st st1 st2 : MachineState} {g : Nat → BitVec 64} {Block : Type} {A B : Cut2} {S : SState} {i : Nat}
  {P : (Nat → BitVec 64) → MachineData → Prop} {B0 : List Region}

/-- **From the return of the run, `Ok(true)`, to `execute_once`'s**: `hs`, the call's two cuts (`segments::run` or `walk::<Mem>`); `hA`, `hm`, `hd`, the walk before the call;
`hrt`, `hb`, `hB`, `hN`, the runtime and the function's blocks there, `F` the objects' and `rest` the plan's (`hrest`); `hback`, `hz`, `ht`, `hB12`, what the run left and its result. -/
theorem run_post_ok {Rel : OnceRel RunTrace Block} (hV : VStable V)
    (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m)
    {V' : ExecVocab} {e : DataMem} (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q)
    {c : Call} (hc : c = onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (hp : Placed code k) (he : Entry c) (hl : EoLabs c)
    (hX : XOff c (InRegions (onceBuf m)) R) (hXr : XRegs c (InRegions (onceBuf m))) (hfree : FreeSpec rt So)
    (hs : RunSite A B S i) (hbn : A.born = []) (hB12 : B = c1230 ∧ WordAt st2.data.dmem (c.fr.base + BitVec.ofNat 64 224) 1 1 ∨ B = c1250) (hD : ∀ a, D a → c.fr.Heapish a) (hA : AtD k c D A P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) (hd : SegIn c st.data st1.data)
    (hrt : c.fr.RtNow (view r H1 fun _ ↦ False) B0 st1.data) (hb : CallBlks c B0 F (onceBuf m)) (hB : B0.Perm (F ++ rest)) (hN : B0.Nodup)
    (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (hsh : HistAt V σ H m (· ∈ onceBuf m) r st1.data.dmem H1) (hla : LiveApart r st1.data.dmem)
    (hback : OnceBack (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt So r r' H1 H1' (F ++ onceBuf m) bl1 st1.data st2.data) (hpc : st2.pc = Host.addrOf (k + i))
    (hsp : rspOf st2.data = rspOf st1.data + 8#64) (htopo : ∃ T, TopologyAt T st2.data.dmem)
    (hK : HeldRows K) (hz : ObjsAt K st2.data.dmem (memA c) (runA c) c.vec z es bl1) (ht : WordAt st2.data.dmem (c.fr.base + BitVec.ofNat 64 216) 8 (2 ^ 64 - 1))
    (hR : ∀ pcs, WordAt st2.data.dmem (runA c + 40#64) 8 pcs →
      Rel program seg (.ok (some (runExec z.1 z.2.1.steps pcs z.2.1.bytecodeCount (cntMax z.1 z.2.1 pcs) es))) (lanesOf z.2.2)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st'.data) st2 := by
  have hcS : c.S = So := by rw [hc]; rfl
  have hback' : OnceBack (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt c.S r r' H1 H1' (F ++ onceBuf m) bl1 st1.data st2.data := hcS ▸ hback
  obtain ⟨hpost, hrtx, hkeep, hlive⟩ := rtX_back he hd.keeps hrt hb hB hN hsh hla hback'
    (Sh := topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) ⟨hback.step.state, htopo⟩
  obtain ⟨g2, hA2, hW, hg⟩ := run_back (K := KRun c R) he hl hs hbn hD hA hX hXr hm hd hrt hb hpc hsp hback.step.df hpost hrtx
  obtain ⟨hmH, hsH, ent, hcH, pcs, rh, hk, hO, rfl, hv, hks⟩ := endObjs_of hK hz
  have hfree' : FreeSpec (sharedRt rt (topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) (fun _ ↦ False) fun _ ↦ True) c.S := by
    rw [hcS]
    exact hfree.shared _ _ _
  refine (once_ok Block hp he hl hX hfree' hrest hg hO ht hW hrtx hB12 hA2).mono fun st' hret ↦ ?_
  subst hc
  refine ⟨hret.pc.trans (retOf_entry h hs2), hret.rsp, once_post_ok hV h hm2 hs2 hret ⟨rfl, hkeep, fun b hb ↦ (hlive b hb).imp_right fun hx i hi ↦ ?_⟩ hv hks (hR pcs ?_)⟩
  · rcases hx i hi with (hy | hy) | hy
    · exact .inl hy
    · refine .inr (.inl ?_)
      rw [← none_of_some (hm2 _)]
      exact hy
    · exact .inr (.inr hy)
  · have := hO.run.counts.2.2.1
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show runA _ + 24#64 = runA _ + BitVec.ofNat 64 24 from rfl, addr_add] at this

#guard_axioms run_post_ok

/-- **From the return of `segments::run`, `Ok(false)`, to `execute_once`'s**, with `Ok(None)`: `hs`, the call's two cuts; `hA`, `hm`, `hd`, the walk before the call;
`hrt`, `hb`, `hB`, `hN`, the runtime and the function's blocks there, `F` the objects' and `rest` the plan's (`hrest`); `hback`, `hz`, `hr`, what the run left and its result; `hkr`, `hkm`: the two drop glues' code. -/
theorem run_post_none {Rel : OnceRel RunTrace Block} (hV : VStable V)
    (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m)
    {V' : ExecVocab} {e : DataMem} (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q)
    {c : Call} (hc : c = onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (hp : Placed code k) (he : Entry c) (hl : EoLabs c)
    (hX : XOff c (InRegions (onceBuf m)) R) (hXr : XRegs c (InRegions (onceBuf m))) (hfree : FreeSpec rt So) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ So) (hdk : DfKept)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hs : RunSite A c1230 S i) (hbn : A.born = []) (hD : ∀ a, D a → c.fr.Heapish a) (hA : AtD k c D A P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) (hd : SegIn c st.data st1.data)
    (hrt : c.fr.RtNow (view r H1 fun _ ↦ False) B0 st1.data) (hb : CallBlks c B0 F (onceBuf m)) (hB : B0.Perm (F ++ rest)) (hN : B0.Nodup)
    (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (hsh : HistAt V σ H m (· ∈ onceBuf m) r st1.data.dmem H1) (hla : LiveApart r st1.data.dmem)
    (hback : OnceBack (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt So r r' H1 H1' (F ++ onceBuf m) bl1 st1.data st2.data) (hpc : st2.pc = Host.addrOf (k + i))
    (hsp : rspOf st2.data = rspOf st1.data + 8#64) (htopo : ∃ T, TopologyAt T st2.data.dmem)
    (hK : HeldRows K) (hz : ObjsAt K st2.data.dmem (memA c) (runA c) c.vec z es bl1) (hr : ResFalse c st2.data.dmem)
    (hR : Rel program seg (.ok none) (lanesOf z.2.2)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st'.data) st2 := by
  have hcS : c.S = So := by rw [hc]; rfl
  have hback' : OnceBack (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt c.S r r' H1 H1' (F ++ onceBuf m) bl1 st1.data st2.data := hcS ▸ hback
  obtain ⟨hpost, hrtx, hkeep, hlive⟩ := rtX_back he hd.keeps hrt hb hB hN hsh hla hback'
    (Sh := topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) ⟨hback.step.state, htopo⟩
  obtain ⟨g2, hA2, hW, hg⟩ := run_back (K := KRun c R) he hl hs hbn hD hA hX hXr hm hd hrt hb hpc hsp hback.step.df hpost hrtx
  obtain ⟨hmH, hsH, ent, hcH, pcs, rh, hk, hO, rfl, hv, hks⟩ := endObjs_of hK hz
  have hfs' := hfs.shared (topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) (fun _ ↦ False) fun _ ↦ True
  have hfree' := hfree.shared (topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) (fun _ ↦ False) fun _ ↦ True
  have hA3 : AtX k c (InRegions (onceBuf m)) c1230 (PG c (InRegions (onceBuf m)) _ (KRun c R) g2 st2.data
      (hsH.block 40 ++ failBlk hmH z.1 hcH rh g2 n1 n2 n3 (hk.block lanesBytes))) g2 st2 :=
    ⟨hA2.pc, hA2.fixed, hA2.wf, hA2.m, hA2.kept, hA2.frame, hA2.outer, hA2.born,
      ⟨hA2.p.df, hA2.p.rt.imp fun _ h ↦ h.perm (failBlk_perm hrest hg), hA2.p.ghosts, fun _ _ ↦ rfl⟩⟩
  have hO' : LeftObjs c st2.data.dmem hmH z.1 hsH hcH rh := ⟨hO.full, ⟨_, hO.run.streams⟩, ⟨_, hO.run.counts⟩, hO.prof, hO.rowsAt⟩
  refine (once_none hp he hl hX (by rw [hcS]; exact hfree') (by rw [hcS]; exact DropGlue.RowSet.rowSetDropH_spec hkr hdk hfs' (by omega))
    (by rw [hcS]; exact MemDrop.memDrop_spec hkm hdk hfs' hSf) hO' hr hW hA3).mono fun st' ⟨hret, hn⟩ ↦ ?_
  subst hc
  refine ⟨hret.pc.trans (retOf_entry h hs2), hret.rsp, once_post hV h hm2 hs2 hret ⟨rfl, hkeep, fun b hb ↦ (hlive b hb).imp_right fun hx i hi ↦ ?_⟩ hv hks hR ⟨hn, rfl⟩⟩
  rcases hx i hi with (hy | hy) | hy
  · exact .inl hy
  · refine .inr (.inl ?_)
    rw [← none_of_some (hm2 _)]
    exact hy
  · exact .inr (.inr hy)

#guard_axioms run_post_none

end

end ProverX64V3Clmul.Execute.ExecOnce
