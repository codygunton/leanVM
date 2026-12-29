module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.SegEnd
public import ProverX64V3Clmul.Execute.ExecOnce.SegRunPost
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `segments::run` returned `Ok(true)`

- `onceBack_hist`: what `segments::run` leaves (`SegRunStep`, for the shared memory's vocabulary `V`), in the words of the walk's vocabulary with the history;
- `xOff_pre`, `xRegs_pre`: the `Vec`'s buffer at the entry is off all that the function reads;
- **`seg_post_ok`**, **`seg_post_none`**: from `segments::run`'s return with `Ok(some y)` or `Ok(none)` to `execute_once`'s with `ExecuteOncePost`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (MemWalkKit ObjsAt WalkW runExec)
open ProverAsm.Model.Execute (Mem Run Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open LeanVM.Semantics (KeccakState LeanIsaProgram)

@[expose] public section

/-- **The two label regions past the dispatch**, `RawTable::NEW`'s template and `.LCPI475_0`: no byte of them is one that the run may write. -/
def LabsRo [Kraken.Labels] (Z : BitVec 64 → Prop) (σz : RtState) (mz : MachineData) : Prop :=
  ∀ q, InRange (addrOf anon15) 32 q ∨ InRange (addrOf lcpi0) 16 q → ¬ HeapByte Z σz mz q

end

public section

variable [Host] {V V' : ExecVocab} {e : DataMem} {Z R D : BitVec 64 → Prop} {σz σ r r' : RtState} {mz m d0 d d' : MachineData} {PR : ProgramRepr} {rt : Runtime} {S So k T : Nat}
  {H H1 H1' Hq : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {F B0 nb : List Region}

/-- **What `segments::run` leaves, with the history.** The walk's state at the call: `hrt`, the runtime with the shared memory `Hq`; `h1` to `h4`, what `Hq` is: the state of
`V` with `H1`, and what happened since the entry. -/
theorem onceBack_hist (hV : VStable V) (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) {c : Call}
    (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hc : c = onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (he : Entry c)
    (hE : EntryLive c) (hd : SegIn c d0 d) (hrt : c.fr.RtNow (view r Hq fun _ ↦ False) B0 d) (hb : CallBlks c B0 F (onceBuf m))
    (h1 : V.Sh.At r d.dmem H1) (h2 : LiveApart r d.dmem) (h3 : ∀ p, Hq p → (d.dmem.get? p).isSome ∧ ¬ r.own p ∧ GotApart p 1)
    (h4 : Since V σ H m (· ∈ onceBuf m) r d.dmem H1 Hq) (hS : S + segRunFrame = So) (hs : SegRunStep V rt S r r' H1 H1' T (F ++ onceBuf m) nb d d') :
    ∃ Hq', OnceBack (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) rt So r r' Hq Hq' (F ++ onceBuf m) nb d d' := by
  have hcσ : c.fr.σ = view σ (HeldMem σ H) fun _ ↦ False := by rw [hc]; rfl
  have hcm : c.fr.m0 = { m with dmem := e } := by rw [hc]; rfl
  have hcS : c.S = So := by rw [hc]; rfl
  have heap : ∀ {p}, c.fr.Heapish p → ¬ Hq p → Src0 V σ H m (· ∈ onceBuf m) p := fun {p} hp hn ↦ by
    unfold SegRun.Fr.Heapish Unm at hp
    rw [hcσ, hcm] at hp
    refine src0_of_heap (d := d) h4 (hp.imp_right fun hp ↦ ?_) h.rt.2.2.1 hn
    rw [← none_of_some (hm2 _)]
    exact hp
  have hqo : ∀ {p}, Hq p → (view r Hq fun _ ↦ False).own p := fun hp ↦ .inr (.inl (.inl hp))
  have hlv : ∀ b ∈ F ++ onceBuf m, b ∈ r.live ∧ ¬ Meets Hq b := fun b hb' ↦
    mem_view.mp ((hrt.live b).mpr ((List.mem_append.mp hb').imp (hb.sub b) (hb.lan b)))
  obtain ⟨Hq', hat, hq', hlim, hst⟩ := hist_step (hV := hV) (h0 := h.histPre) (F := F ++ onceBuf m) (W := WalkW d (F ++ onceBuf m)) h1 h2 h3 h4 (hS ▸ hs.step)
    (fun p hp ↦ heap (hrt.own p (.inl hp)) fun hx ↦ (h3 p hx).2.1 hp)
    (fun p hp ↦ by
      refine heap ?_ fun hx ↦ isNone_absurd (h3 p hx).1 hp
      exact SegRun.Fr.Keeps.heapish hd.keeps hp)
    (fun b hb' ↦ ⟨(hlv b hb').1, fun i hi ↦ by
      rcases List.mem_append.mp hb' with hx | hx
      · exact heap (hrt.heapish (hb.sub b hx) i hi) fun hq ↦ (hlv b hb').2 ⟨_, hq, inRange_add hi⟩
      · exact .inr (.inr ⟨b, .inl hx, inRange_add hi⟩)⟩)
    (fun p hp hq ↦ (wOwn_call he hE hrt hd hb p hp).1 (hqo hq))
    (fun p hq hp ↦ he.ok.not_scratchRet_of_heapish (hrt.own p (hqo hq)) (he.ok.scratch_sub hd.rsp (by rw [show c.fr.S = So from hcS]; exact scratchRet_of_scratch' hp)))
  have srcq : ∀ p, Source r d (segRunFrees V r H1 (F ++ onceBuf m) d) p →
      Source r d (fun b ↦ b ∈ F ++ onceBuf m ∨ b ∈ r.live ∧ Meets Hq b) p := fun p hp ↦
    hp.imp_right (·.imp_right fun ⟨b, hx, hin⟩ ↦ ⟨b, hx.imp_right fun hx ↦ by
      obtain ⟨g1, q, g2, g3⟩ := V.frees_held h1 hx (Nat.zero_lt_of_lt hin)
      exact ⟨g1, q, h4.held_mono (d := d) (.inl g2), g3⟩, hin⟩)
  refine ⟨Hq', hst, fun b hb' ↦ ?_, fun b hb' ↦ .inr fun i hi ↦ srcq _ ((hs.out.2 b hb').2.2.2 i hi), hs.apart⟩
  obtain ⟨-, g2, g3, g4⟩ := hs.out.2 b hb'
  refine ⟨g2, fun ⟨q, hq, hin⟩ ↦ ?_⟩
  rcases (hq' q).mp hq with hx | hx
  · exact free_off hs.step.post.2.2.1 g2 g3 hin hx
  · obtain ⟨i, hi, rfl⟩ := range_exists hin
    exact (hlim _ hx).2 (g4 i hi)

/-- **The `Vec`'s buffer is off the stack, the result and the `Vec`.** -/
theorem xOff_pre (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) {V' : ExecVocab} {H' : BitVec 64 → Prop}
    {e : DataMem} : XOff (onceCall V' rt So σ H' program { m with dmem := e }) (InRegions (onceBuf m)) fun _ ↦ False := by
  have hx : ∀ a, InRegions (onceBuf m) a → ¬ scratchRet m (So + frameSize) a ∧ ∀ o ∈ onceWr m ++ onceRd m, ¬ InRange o.1 o.2 a := fun a ⟨b, hb, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hin
    exact (h.buf b hb).2.2 i hi
  exact ⟨fun a ha ↦ (hx a ha).1, fun a ha ↦ (hx a ha).2 (reg m .rdi, 296) (by simp [onceWr]), fun a ha ↦ (hx a ha).2 (reg m .r9, 24) (by simp [onceWr]),
    fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- **The `Vec`'s buffer is off what the function reads.** -/
theorem xRegs_pre (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) (hC : LabsRo Z σz mz) {V' : ExecVocab}
    {H' : BitVec 64 → Prop} {e : DataMem} : XRegs (onceCall V' rt So σ H' program { m with dmem := e }) (InRegions (onceBuf m)) := by
  have hx : ∀ a, InRegions (onceBuf m) a → ∀ o ∈ onceWr m ++ onceRd m, ¬ InRange o.1 o.2 a := fun a ⟨b, hb, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hin
    exact ((h.buf b hb).2.2 i hi).2
  have hl : ∀ a, InRegions (onceBuf m) a → HeapByte Z σz mz a := fun a ⟨b, hb, hin⟩ ↦ (h.run.1.live b (h.buf b hb).1 a hin).heap
  exact ⟨fun a ha ↦ hx a ha (reg m .rsi, 216) (by simp [onceRd]), fun a ha ↦ hx a ha (reg m .r8, 48) (by simp [onceRd]),
    fun l hl' i hi ⟨b, hb, hin⟩ ↦ h.rt.2.2.2.2.1.2.1 b (h.buf b hb).1 l hl' i hi hin,
    fun a ha hin ↦ hC a (.inl hin) (hl a ha), fun a ha hin ↦ hC a (.inr hin) (hl a ha)⟩

variable {rest : List Region} {n1 n2 n3 threads : Nat} {K : MemWalkKit} {y : WalkState GPow} {es : List Emit} {st st1 st2 : MachineState} {g : Nat → BitVec 64}
  {Block : Type} {P : (Nat → BitVec 64) → MachineData → Prop} {A : Cut2} {SA : SState} {B : Cut2} {i : Nat}

/-- **From `segments::run`'s return, `Ok(some y)`, to `execute_once`'s.** The walk's entry memory `e` is the call's but for held bytes (`hm2`, `hs2`), as after
the restart past the dispatch; the vocabulary `V'` of the walk is free. `hA`, `hm`, `hd`: the walk to the call, `st1` the call's state; `hrt`, `hb`, `hB`, `hN`, `hrest`: the
runtime and the function's blocks there, `F` the objects' and `rest` the plan's; `h1`, `h3`, `h4`: the shared memory there with its history; `hs`, `hz`, `ht`, `hn`: `SegRunPostShared` with
`Ok(some y)`; `hR`: the results allow this run. -/
theorem seg_post_ok {Rel : OnceRel RunTrace Block} (hV : VStable V) (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) {c : Call}
    (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q)
    (hc : c = onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (hp : Placed code k) (he : Entry c) (hE : EntryLive c)
    (hl : EoLabs c) (hC : LabsRo Z σz mz) (hfree : FreeSpec rt So) (hD : ∀ a, D a → c.fr.Heapish a) (hA : AtD k c D c1216 P g st)
    (hm : Match (c1216.envAt k g st.data) wv1216.S2 st1.data) (hd : SegIn c st.data st1.data) (hrt : c.fr.RtNow (view r Hq fun _ ↦ False) B0 st1.data)
    (hb : CallBlks c B0 F (onceBuf m)) (hB : B0.Perm (F ++ rest)) (hN : B0.Nodup) (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (h1 : V.Sh.At r st1.data.dmem H1)
    (h2 : LiveApart r st1.data.dmem) (h3 : ∀ p, Hq p → (st1.data.dmem.get? p).isSome ∧ ¬ r.own p ∧ GotApart p 1)
    (h4 : Since V σ H m (· ∈ onceBuf m) r st1.data.dmem H1 Hq) (hS : S + segRunFrame = So)
    (hs : SegRunStep V rt S r r' H1 H1' T (F ++ onceBuf m) nb st1.data st2.data) (hpc : st2.pc = Host.addrOf (k + 1230))
    (hsp : rspOf st2.data = rspOf st1.data + 8#64) (hK : HeldRows K)
    (hz : ObjsAt K st2.data.dmem (reg st1.data .rdx) (reg st1.data .rcx) (reg st1.data .r8) y es nb)
    (ht : WordAt st2.data.dmem (reg st1.data .rdi) 8 (2 ^ 64 - 1) ∧ WordAt st2.data.dmem (reg st1.data .rdi + 8#64) 1 1) {pcs : Nat}
    (hn : WordAt st2.data.dmem (reg st1.data .rcx + 40#64) 8 pcs)
    (hR : Rel program seg (.ok (some (runExec y.1 y.2.1.steps pcs y.2.1.bytecodeCount (cntMax y.1 y.2.1 pcs) es))) (lanesOf y.2.2)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st'.data) st2 := by
  obtain ⟨Hq', hback⟩ := onceBack_hist hV h hm2 hc he hE hd hrt hb h1 h2 h3 h4 hS hs
  rw [hd.rdx, hd.rcx, hd.r8] at hz
  rw [hd.rcx] at hn
  rw [hd.rdi] at ht
  have hX : XOff c (InRegions (onceBuf m)) fun _ ↦ False := hc ▸ xOff_pre h
  have hXr : XRegs c (InRegions (onceBuf m)) := hc ▸ xRegs_pre h hC
  have hv := ht.2
  rw [show c.fr.base + 216#64 + 8#64 = c.fr.base + BitVec.ofNat 64 224 from addr_add _ 216 8] at hv
  refine run_post_ok (K := K) hV h hm2 hs2 hc hp he hl hX hXr hfree site_seg rfl (.inl ⟨rfl, hv⟩) hD hA hm hd hrt hb hB hN hrest ⟨H1, h1, h2, h3, h4⟩ h2 hback hpc hsp
    ⟨T, hs.topo⟩ hK hz ht.1 fun pcs' hp' ↦ ?_
  obtain rfl : pcs' = pcs := hp'.2.symm.trans hn.2
  exact hR

/-- **From `segments::run`'s return, `Ok(none)`, to `execute_once`'s**, `Ok(None)`. The walk's entry memory `e` is the call's but for held bytes (`hm2`, `hs2`), as after
the restart past the dispatch; the vocabulary `V'` of the walk is free. `hA`, `hm`, `hd`: the walk to the call, `st1` the call's state; `hrt`, `hb`, `hB`, `hN`, `hrest`: the
runtime and the function's blocks there, `F` the objects' and `rest` the plan's; `h1`, `h3`, `h4`: the shared memory there with its history; `hs`, `hz`, `ht`, `hn`: `SegRunPostShared` with
`Ok(none)`; `hkr`, `hkm`: the two drop glues' code; `hR`: the results allow `Ok(None)`. -/
theorem seg_post_none {Rel : OnceRel RunTrace Block} (hV : VStable V) (h : ExecuteOncePre V Z σz mz PR rt (So + frameSize) σ H x program bl seg m) {c : Call}
    (hm2 : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs2 : ∀ q, ¬ HeldMem σ H q → e.get? q = m.dmem.get? q)
    (hc : c = onceCall V' rt So σ (HeldMem σ H) program { m with dmem := e }) (hp : Placed code k) (he : Entry c) (hE : EntryLive c)
    (hl : EoLabs c) (hC : LabsRo Z σz mz) (hfree : FreeSpec rt So) {Sf kr km : Nat} (hfs : FreeSpec rt Sf) (hSf : Sf + 64 ≤ So) (hdk : DfKept)
    (hkr : Placed DropGlue.RowSet.rsCode kr) (hkm : Placed ExecuteMemMem.code km) (hD : ∀ a, D a → c.fr.Heapish a) (hA : AtD k c D c1216 P g st)
    (hm : Match (c1216.envAt k g st.data) wv1216.S2 st1.data) (hd : SegIn c st.data st1.data) (hrt : c.fr.RtNow (view r Hq fun _ ↦ False) B0 st1.data)
    (hb : CallBlks c B0 F (onceBuf m)) (hB : B0.Perm (F ++ rest)) (hN : B0.Nodup) (hrest : rest.Perm (planBlk g n1 n2 n3 [])) (h1 : V.Sh.At r st1.data.dmem H1)
    (h2 : LiveApart r st1.data.dmem) (h3 : ∀ p, Hq p → (st1.data.dmem.get? p).isSome ∧ ¬ r.own p ∧ GotApart p 1)
    (h4 : Since V σ H m (· ∈ onceBuf m) r st1.data.dmem H1 Hq) (hS : S + segRunFrame = So)
    (hs : SegRunStep V rt S r r' H1 H1' T (F ++ onceBuf m) nb st1.data st2.data) (hpc : st2.pc = Host.addrOf (k + 1230))
    (hsp : rspOf st2.data = rspOf st1.data + 8#64) (hK : HeldRows K)
    (hz : ObjsAt K st2.data.dmem (reg st1.data .rdx) (reg st1.data .rcx) (reg st1.data .r8) y es nb)
    (ht : WordAt st2.data.dmem (reg st1.data .rdi) 8 (2 ^ 64 - 1) ∧ WordAt st2.data.dmem (reg st1.data .rdi + 8#64) 1 0)
    (hR : Rel program seg (.ok none) (lanesOf y.2.2)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ExecuteOncePost V Rel (runRepr Block) rt (So + frameSize) σ H program seg m st'.data) st2 := by
  obtain ⟨Hq', hback⟩ := onceBack_hist hV h hm2 hc he hE hd hrt hb h1 h2 h3 h4 hS hs
  rw [hd.rdx, hd.rcx, hd.r8] at hz
  rw [hd.rdi] at ht
  have hX : XOff c (InRegions (onceBuf m)) fun _ ↦ False := hc ▸ xOff_pre h
  have hXr : XRegs c (InRegions (onceBuf m)) := hc ▸ xRegs_pre h hC
  have hv := ht.2
  rw [show c.fr.base + 216#64 + 8#64 = c.fr.base + BitVec.ofNat 64 224 from addr_add _ 216 8] at hv
  exact run_post_none (K := K) hV h hm2 hs2 hc hp he hl hX hXr hfree hfs hSf hdk hkr hkm site_seg rfl hD hA hm hd hrt hb hB hN hrest ⟨H1, h1, h2, h3, h4⟩ h2 hback hpc hsp
    ⟨T, hs.topo⟩ hK hz ⟨ht.1, hv⟩ hR

#guard_axioms onceBack_hist
#guard_axioms seg_post_ok
#guard_axioms seg_post_none

end

end ProverX64V3Clmul.Execute.ExecOnce
