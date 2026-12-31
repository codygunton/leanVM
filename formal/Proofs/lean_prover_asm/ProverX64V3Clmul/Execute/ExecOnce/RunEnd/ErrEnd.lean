module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.OnceErr
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.SegHist
public import ProverAsm.Contract.Prove.SetupsSet
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the return of the run to `ExecuteOncePost`, `Err`

- `lanes_read`: mapped bytes are lane states;
- **`run_post_err`**: the run has returned an error (`ErrAt`, `ErrIs`, `RunTaken`): `execute_once` returns with `ExecuteOncePost`, the slot holding it. **`run_post_err_topology`**: and `TOPOLOGY` is set there, also where the entry did not have it;
- **`seg_post_err`**, **`seg_post_err_topology`**: the same from `segments::run`'s return.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs RowsHdr okBlocks rowSetBlocks lanesBytes runExec MemWalkKit ObjsAt RowSetHolds stepRows RowSetAt RunTaken MemFullAt)
open ProverX64V3Clmul.Execute.SegRun (ErrAt ErrIs)
open ProverAsm.Model.Execute (Mem Run WalkState ExecError)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState)

public section

/-- **Mapped bytes are lane states.** -/
theorem lanes_read {d : DataMem} {p : BitVec 64} {n cap : Nat} (hm : ∀ j < lanesBytes * cap, (d.get? (p + BitVec.ofNat 64 j)).isSome) (hn : n ≤ cap)
    (h0 : p ≠ 0) (h8 : p.toNat % 8 = 0) : ∃ ks, LanesAt d p n ks := by
  have hb : lanesBytes = 200 := rfl
  refine ⟨⟨(List.range n).map fun x ↦ Vector.ofFn fun l : Fin 25 ↦ UInt64.ofNat (wordOf d (off p (200 * x + 8 * l.val)) 8)⟩, by simp, h0, h8,
    fun x hx l hl ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · have hx : x < n := by simpa using hx
    rw [addr_add]
    exact hm _ (by rw [hb]; omega)
  · simp only [List.getElem_map, List.getElem_range, Vector.getElem_ofFn, UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (wordOf_lt_pow d _ 8)).symm

/-- **The order of the drops** after an error: `streams`, `bytecode_count` and the `RowSet` are empty. `rest`: the plan's blocks. -/
theorem errBlk_perm {hm : MemHdrs} {y : Mem GPow} {hk : VecHdr} {eb rest : List Region} {n1 n2 n3 : Nat} {g g0 : Nat → BitVec 64}
    (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (hg : ∀ j < 180, g0 j = g j) :
    ((hm.blocks y ++ hk.block lanesBytes ++ eb) ++ rest).Perm
      ((⟨0, 8⟩ : VecHdr).block 40 ++ failBlk hm y ⟨0, 4⟩ (List.replicate 6 ⟨⟨0, 8⟩, []⟩) g0 n1 n2 n3 (eb ++ hk.block lanesBytes)) := by
  refine (hrest.append_left _).trans ?_
  have e1 : (⟨0, 8⟩ : VecHdr).block 40 = [] := by decide
  have e2 : (⟨0, 4⟩ : VecHdr).block 4 = [] := by decide
  have e3 : rowSetDrop (List.replicate 6 ⟨⟨0, 8⟩, []⟩) = [] := by decide
  unfold failBlk planBlk
  rw [e1, e2, e3, hg 31 (by decide), hg 32 (by decide), hg 34 (by decide), hg 35 (by decide), hg 69 (by decide), hg 70 (by decide), ← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add, Multiset.coe_nil]
  abel

/-- The runtime past the first dispatch has `TOPOLOGY` set. -/
theorem topology_of_topoShared [Kraken.Labels] {W : ExecVocab} {rt : Runtime} {K P : BitVec 64 → Prop} {σ : RtState} {d : DataMem} (h : (sharedRt rt (topoShared W) K P).Inv σ d) : TopologySet d := by
  obtain ⟨r, H, d₁, h1, -, -, ⟨⟨hat, T, hT⟩, -⟩, h5⟩ := h
  refine ⟨T, ProverX64V3Clmul.Runtime.TopologyAt.of_agree hT fun i hi ↦ h5 _ ?_⟩
  rw [h1]
  exact .inr (.inl (.inl (W.topology hat _ (inRange_add (Nat.lt_of_lt_of_le hi (by decide))))))

variable [Host] {V : ExecVocab} {Z R D : BitVec 64 → Prop} {σz σ r r' : RtState} {mz m : MachineData} {PR : ProgramRepr} {rt : Runtime} {So k : Nat}
  {H H1 H1' : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}
  {F rest eb : List Region} {n1 n2 n3 n : Nat} {hmH : MemHdrs} {y : Mem GPow} {hk : VecHdr} {e' : ExecError}
  {st st1 st2 : MachineState} {g : Nat → BitVec 64} {Block : Type} {A B : Cut2} {S : SState} {i : Nat}
  {P : (Nat → BitVec 64) → MachineData → Prop} {B0 : List Region}

/-- `run_post_err` with `TOPOLOGY` set at the return. -/
theorem run_post_err_topology {Rel : OnceRel RunTrace Block} (hV : VStable V)
    (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m)
    {V' : ExecVocab} {e : DataMem} (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q)
    {c : Call} (hc : c = onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (hp : Placed code k) (he : Entry c) (hl : EoLabs c)
    (hX : XOff c (InRegions (onceBuf m)) R) (hXr : XRegs c (InRegions (onceBuf m))) (hfree : FreeSpec rt So) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ So) (hdk : DfKept)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hs : RunSite A B S i) (hBc : B = c1230 ∨ B = c1250) (hbn : A.born = []) (hD : ∀ a, D a → c.fr.Heapish a) (hA : AtD k c D A P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) (hd : SegIn c st.data st1.data)
    (hrt : c.fr.RtNow (view r H1 fun _ ↦ False) B0 st1.data) (hb : CallBlks c B0 F (onceBuf m)) (hB : B0.Perm (F ++ rest)) (hN : B0.Nodup)
    (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (hsh : HistAt V σ H m (· ∈ onceBuf m) r st1.data.dmem H1) (hla : LiveApart r st1.data.dmem)
    (hback : OnceBack (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt So r r' H1 H1' (F ++ onceBuf m) (hmH.blocks y ++ hk.block lanesBytes ++ eb) st1.data st2.data) (hpc : st2.pc = Host.addrOf (k + i))
    (hsp : rspOf st2.data = rspOf st1.data + 8#64) (htopo : ∃ T, TopologyAt T st2.data.dmem)
    (hM : MemFullAt st2.data.dmem (memA c) hmH y) (hv : VecHdrAt st2.data.dmem c.vec hk n) (htk : RunTaken st2.data.dmem (runA c))
    (ha : ErrAt st2.data.dmem (c.fr.base + BitVec.ofNat 64 216) eb) (hi : ErrIs st2.data.dmem (c.fr.base + BitVec.ofNat 64 216) e')
    (hal : hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0)
    (hR : ∀ ks, Rel program seg (.error e') ks) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st'.data ∧ TopologySet st'.data.dmem) st2 := by
  have hcS : c.S = So := by rw [hc]; rfl
  have hback' : OnceBack (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt c.S r r' H1 H1' (F ++ onceBuf m) (hmH.blocks y ++ hk.block lanesBytes ++ eb) st1.data st2.data := hcS ▸ hback
  obtain ⟨hpost, hrtx, hkeep, hlive⟩ := rtX_back he hd.keeps hrt hb hB hN hsh hla hback'
    (Sh := topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) ⟨hback.step.state, htopo⟩
  obtain ⟨g2, hA2, hW, hg⟩ := run_back (K := KRun c R) he hl hs hbn hD hA hX hXr hm hd hrt hb hpc hsp hback.step.df hpost hrtx
  obtain ⟨ks, hks⟩ := lanes_read (d := st2.data.dmem) (p := hk.ptr) (n := n) (cap := hk.cap.toNat) (fun j hj ↦ by
    have h0 : hk.cap ≠ 0 := fun e0 ↦ by
      rw [e0, show (0 : BitVec 64).toNat = 0 from rfl] at hj
      omega
    have hbm : (hk.ptr, lanesBytes * hk.cap.toNat) ∈ (hmH.blocks y ++ hk.block lanesBytes ++ eb) ++ rest := by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      unfold VecHdr.block
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _
    exact (hrtx.at'.2.1.2.2 _ ((hrtx.live _).mpr (.inl hbm))).1 j hj) hv.2.2.2 hal.1 hal.2
  have hfs' := hfs.shared (topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) (fun _ ↦ False) fun _ ↦ True
  have hfree' := hfree.shared (topoShared (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre)) (fun _ ↦ False) fun _ ↦ True
  have hA3 : AtX k c (InRegions (onceBuf m)) B (PG c (InRegions (onceBuf m)) _ (KRun c R) g2 st2.data
      ((⟨0, 8⟩ : VecHdr).block 40 ++ failBlk hmH y ⟨0, 4⟩ (List.replicate 6 ⟨⟨0, 8⟩, []⟩) g2 n1 n2 n3 (eb ++ hk.block lanesBytes))) g2 st2 :=
    ⟨hA2.pc, hA2.fixed, hA2.wf, hA2.m, hA2.kept, hA2.frame, hA2.outer, hA2.born,
      ⟨hA2.p.df, hA2.p.rt.imp fun _ h ↦ h.perm (errBlk_perm hrest hg), hA2.p.ghosts, fun _ _ ↦ rfl⟩⟩
  have hO' : LeftObjs c st2.data.dmem hmH y ⟨0, 8⟩ ⟨0, 4⟩ (List.replicate 6 ⟨⟨0, 8⟩, []⟩) := ⟨hM, ⟨_, htk.1⟩, ⟨_, htk.2.1⟩, htk.2.2.2.2, htk.2.2.1⟩
  refine (once_err Block hp he hl hX (by rw [hcS]; exact hfree') (by rw [hcS]; exact DropGlue.RowSet.rowSetDropH_spec hkr hdk hfs' (by omega))
    (by rw [hcS]; exact MemDrop.memDrop_spec hkm hdk hfs' hSf) hO' ha hi hW hBc hA3).mono fun st' ⟨hret, hn⟩ ↦ ?_
  subst hc
  have hset : TopologySet st'.data.dmem := hret.rt.elim fun _ h ↦ topology_of_topoShared h.at'.1
  refine ⟨hret.pc.trans (retOf_entry h hs2), hret.rsp, once_post hV h hm2 hs2 hret ⟨rfl, hkeep, fun b hb ↦ (hlive b hb).imp_right fun hx i hi ↦ ?_⟩ hv hks (hR ks) hn, hset⟩
  rcases hx i hi with (hy | hy) | hy
  · exact .inl hy
  · refine .inr (.inl ?_)
    rw [← none_of_some (hm2 _)]
    exact hy
  · exact .inr (.inr hy)

/-- **From the return of the run, `Err`, to `execute_once`'s**, the slot holding the error `e'` with its blocks `eb`: `hs`, the call's two cuts (`segments::run` or `walk::<Mem>`);
`hA`, `hm`, `hd`, the walk before the call; `hrt`, `hb`, `hB`, `hN`, the runtime and the function's blocks there, `F` the objects' and `rest` the plan's (`hrest`); `hback`, `hM`, `hv`, `htk`,
`ha`, `hi`, what the run left and its result. `hal`: the `Vec`'s pointer is not null and is aligned; the runs' postconditions do not say this of an error. -/
theorem run_post_err {Rel : OnceRel RunTrace Block} (hV : VStable V)
    (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m)
    {V' : ExecVocab} {e : DataMem} (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q)
    {c : Call} (hc : c = onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (hp : Placed code k) (he : Entry c) (hl : EoLabs c)
    (hX : XOff c (InRegions (onceBuf m)) R) (hXr : XRegs c (InRegions (onceBuf m))) (hfree : FreeSpec rt So) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ So) (hdk : DfKept)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km)
    (hs : RunSite A B S i) (hBc : B = c1230 ∨ B = c1250) (hbn : A.born = []) (hD : ∀ a, D a → c.fr.Heapish a) (hA : AtD k c D A P g st)
    (hm : Match (A.envAt k g st.data) S st1.data) (hd : SegIn c st.data st1.data)
    (hrt : c.fr.RtNow (view r H1 fun _ ↦ False) B0 st1.data) (hb : CallBlks c B0 F (onceBuf m)) (hB : B0.Perm (F ++ rest)) (hN : B0.Nodup)
    (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (hsh : HistAt V σ H m (· ∈ onceBuf m) r st1.data.dmem H1) (hla : LiveApart r st1.data.dmem)
    (hback : OnceBack (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt So r r' H1 H1' (F ++ onceBuf m) (hmH.blocks y ++ hk.block lanesBytes ++ eb) st1.data st2.data) (hpc : st2.pc = Host.addrOf (k + i))
    (hsp : rspOf st2.data = rspOf st1.data + 8#64) (htopo : ∃ T, TopologyAt T st2.data.dmem)
    (hM : MemFullAt st2.data.dmem (memA c) hmH y) (hv : VecHdrAt st2.data.dmem c.vec hk n) (htk : RunTaken st2.data.dmem (runA c))
    (ha : ErrAt st2.data.dmem (c.fr.base + BitVec.ofNat 64 216) eb) (hi : ErrIs st2.data.dmem (c.fr.base + BitVec.ofNat 64 216) e')
    (hal : hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0)
    (hR : ∀ ks, Rel program seg (.error e') ks) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st'.data) st2 :=
  (run_post_err_topology hV h hm2 hs2 hc hp he hl hX hXr hfree hfs hSf hdk hkr hkm hs hBc hbn hD hA hm hd hrt hb hB hN hrest hsh hla hback hpc hsp htopo hM hv htk ha hi hal hR).mono fun _ ⟨a1, a2, a3, _⟩ ↦ ⟨a1, a2, a3⟩

#guard_axioms run_post_err

variable {V' : ExecVocab} {e : DataMem} {Hq : BitVec 64 → Prop} {T : Nat}

/-- `seg_post_err` with `TOPOLOGY` set at the return. -/
theorem seg_post_err_topology {S : Nat} {Rel : OnceRel RunTrace Block} (hV : VStable V) (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) {c : Call}
    (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q)
    (hc : c = onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (hp : Placed code k) (he : Entry c) (hE : EntryLive c)
    (hl : EoLabs c) (hC : LabsRo Z σz mz) (hfree : FreeSpec rt So) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ So) (hdk : DfKept)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km) (hD : ∀ a, D a → c.fr.Heapish a) (hA : AtD k c D c1216 P g st)
    (hm : Match (c1216.envAt k g st.data) wv1216.S2 st1.data) (hd : SegIn c st.data st1.data) (hrt : c.fr.RtNow (view r Hq fun _ ↦ False) B0 st1.data)
    (hb : CallBlks c B0 F (onceBuf m)) (hB : B0.Perm (F ++ rest)) (hN : B0.Nodup) (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (h1 : V.Sh.At r st1.data.dmem H1)
    (h2 : LiveApart r st1.data.dmem) (h3 : ∀ p, Hq p → (st1.data.dmem.get? p).isSome ∧ ¬ r.own p ∧ GotApart p 1)
    (h4 : Since V σ H m (· ∈ onceBuf m) r st1.data.dmem H1 Hq) (hS : S + segRunFrame = So)
    (hs : SegRunStep V rt S r r' H1 H1' T (F ++ onceBuf m) (hmH.blocks y ++ hk.block lanesBytes ++ eb) st1.data st2.data) (hpc : st2.pc = Host.addrOf (k + 1230))
    (hsp : rspOf st2.data = rspOf st1.data + 8#64) (hM : MemFullAt st2.data.dmem (reg st1.data .rdx) hmH y)
    (hv : VecHdrAt st2.data.dmem (reg st1.data .r8) hk n) (htk : RunTaken st2.data.dmem (reg st1.data .rcx)) (ha : ErrAt st2.data.dmem (reg st1.data .rdi) eb)
    (hi : ErrIs st2.data.dmem (reg st1.data .rdi) e') (hal : hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0) (hR : ∀ ks, Rel program seg (.error e') ks) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st'.data ∧ TopologySet st'.data.dmem) st2 := by
  obtain ⟨Hq', hback⟩ := onceBack_hist hV h hm2 hc he hE hd hrt hb h1 h2 h3 h4 hS hs
  rw [hd.rdx] at hM
  rw [hd.rcx] at htk
  rw [hd.r8] at hv
  rw [hd.rdi] at ha hi
  have hX : XOff c (InRegions (onceBuf m)) fun _ ↦ False := hc ▸ xOff_pre h
  have hXr : XRegs c (InRegions (onceBuf m)) := hc ▸ xRegs_pre h hC
  exact run_post_err_topology hV h hm2 hs2 hc hp he hl hX hXr hfree hfs hSf hdk hkr hkm site_seg (.inl rfl) rfl hD hA hm hd hrt hb hB hN hrest ⟨H1, h1, h2, h3, h4⟩ h2 hback hpc hsp
    ⟨T, hs.topo⟩ hM hv htk ha hi hal hR

/-- **From `segments::run`'s return, an error, to `execute_once`'s.** The premises are `seg_post_none`'s, with `SegRunPostShared`'s clause of an error for `hM` to `hi`. `hal`: not in that clause. -/
theorem seg_post_err {S : Nat} {Rel : OnceRel RunTrace Block} (hV : VStable V) (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) {c : Call}
    (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q)
    (hc : c = onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (hp : Placed code k) (he : Entry c) (hE : EntryLive c)
    (hl : EoLabs c) (hC : LabsRo Z σz mz) (hfree : FreeSpec rt So) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ So) (hdk : DfKept)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km) (hD : ∀ a, D a → c.fr.Heapish a) (hA : AtD k c D c1216 P g st)
    (hm : Match (c1216.envAt k g st.data) wv1216.S2 st1.data) (hd : SegIn c st.data st1.data) (hrt : c.fr.RtNow (view r Hq fun _ ↦ False) B0 st1.data)
    (hb : CallBlks c B0 F (onceBuf m)) (hB : B0.Perm (F ++ rest)) (hN : B0.Nodup) (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (h1 : V.Sh.At r st1.data.dmem H1)
    (h2 : LiveApart r st1.data.dmem) (h3 : ∀ p, Hq p → (st1.data.dmem.get? p).isSome ∧ ¬ r.own p ∧ GotApart p 1)
    (h4 : Since V σ H m (· ∈ onceBuf m) r st1.data.dmem H1 Hq) (hS : S + segRunFrame = So)
    (hs : SegRunStep V rt S r r' H1 H1' T (F ++ onceBuf m) (hmH.blocks y ++ hk.block lanesBytes ++ eb) st1.data st2.data) (hpc : st2.pc = Host.addrOf (k + 1230))
    (hsp : rspOf st2.data = rspOf st1.data + 8#64) (hM : MemFullAt st2.data.dmem (reg st1.data .rdx) hmH y)
    (hv : VecHdrAt st2.data.dmem (reg st1.data .r8) hk n) (htk : RunTaken st2.data.dmem (reg st1.data .rcx)) (ha : ErrAt st2.data.dmem (reg st1.data .rdi) eb)
    (hi : ErrIs st2.data.dmem (reg st1.data .rdi) e') (hal : hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0) (hR : ∀ ks, Rel program seg (.error e') ks) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st'.data) st2 :=
  (seg_post_err_topology hV h hm2 hs2 hc hp he hE hl hC hfree hfs hSf hdk hkr hkm hD hA hm hd hrt hb hB hN hrest h1 h2 h3 h4 hS hs hpc hsp hM hv htk ha hi hal hR).mono fun _ ⟨a1, a2, a3, _⟩ ↦ ⟨a1, a2, a3⟩

#guard_axioms seg_post_err

end

end ProverX64V3Clmul.Execute.ExecOnce
