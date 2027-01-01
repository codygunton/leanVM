module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.BindCall
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.HeadStep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Sent
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Elems
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutRow
import ProverAsm.Heavy

/-!
# A round's polynomial is sent (x86-64)

`CoefCut.step`: from `.L596` (`6702`) over the call of `bind` to `RoundCut i` (`6709`), or to a refused allocation of `bind`'s. `Fits` are the entry's bounds that the calls need.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF WRow TailStateW)
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Layer.Bind
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open Row (lf LayerArgs LayerEntry LayerRefused layerCode)

@[expose] public section

/-- **The entry's bounds**: no challenge of a grind waits, the proof and the point are short. -/
structure Fits (a : LayerArgs) : Prop where
  ground : a.sponge.ground = none
  proof : a.proof.length < 2 ^ 32
  point : a.claim.point.length ≤ 64

/-- At the call of `bind`. -/
def toBI : To where
  stop := .call bindLabel 6709
  rsp := 8
  regs := [(.rdi, .reg .r12), (.rsi, fL 592), (.rdx, .ptr 0 (.ofNat 1328)), (.rcx, .ptr 0 (.ofNat 1904)), (.r8, .ptr 0 (.ofNat 1448)),
    (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15)]
  fr := [(8, 16)]

end

public section

theorem biRun : ∃ lv, run code jumpTargets [] 6702 (arS [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toBI].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

theorem bind_site : (6708, some bindLabel) ∈ callsIn layerCode 0 layerCode.length := by heavy_decide

theorem bind_named : bindLabel ∉ ProverAsm.Runtime.X64.stopEntries ∧ '@' ∉ bindLabel.toList := by decide +kernel

theorem coefsW_length (a : LayerArgs) (i : Nat) (s : E) (tw : TailStateW) (padsW : Array WRow) (v : E) : (coefsW a i s tw padsW v).length = 3 := by
  unfold coefsW
  dsimp only
  split <;> rfl

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData}

/-- The run with its blocks in another order. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.perm (h : LRun c lines bl sp pf pv σ m) (hp : bl.Perm bl') : LRun c lines bl' sp pf pv σ m :=
  { h with
    blocks := fun b hb ↦ h.blocks b (hp.mem_iff.mpr hb)
    blApart := hp.pairwise h.blApart fun h ↦ h.symm
    blOff := fun b hb ↦ h.blOff b (hp.mem_iff.mpr hb) }

/-- The run's frame is the cut's. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Base.body {rt : Runtime} {S : Nat} {a : LayerArgs} {m0 : MachineData} (h : Base (a.call rt S m0) lines bl sp pf pv σ 16 m) : Body rt S a m0 lines bl sp pf pv σ m :=
  ⟨h.rsp.trans (lf_eq (a.call rt S m0) 0).symm, h.rbp, h.df, h.saved, h.run⟩

theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Body.base {rt : Runtime} {S : Nat} {a : LayerArgs} {m0 : MachineData} (h : Body rt S a m0 lines bl sp pf pv σ m) : Base (a.call rt S m0) lines bl sp pf pv σ 16 m :=
  ⟨h.rsp.trans (lf_eq (a.call rt S m0) 0), h.rbp, h.df, h.saved, h.run⟩

/-- Two blocks of the run have no byte in common. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.apart_byte (h : LRun c lines bl sp pf pv σ m) {b b' : Region} (hb : b ∈ bl) (hb' : b' ∈ bl) (hA : Apart b.1 b.2 b'.1 b'.2) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬InRange b'.1 b'.2 q :=
  apart_not (h.frame.2.2.1.2.2 b (h.blocks b hb).1).2.1 (h.frame.2.2.1.2.2 b' (h.blocks b' hb').1).2.1 hA hq

/-- **The entry's bounds.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Row.LayerEntry.fits {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off d : Nat} {a : LayerArgs} {m0 : MachineData} (h : LayerEntry rt S tb cell off a d m0)
    (he : LEntry (a.call rt S m0)) : Fits a := by
  refine ⟨h.ground, h.proof, ?_⟩
  have h1 : a.table.1.toNat + 8 * a.table.2 ≤ 2 ^ 64 := (he.rsOk (a.table.1, 8 * a.table.2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_self ..)))))).1
  have h2 := h.scratch.1
  have h3 := h.point
  by_contra hn
  have : 2 ^ 49 ≤ 2 ^ (packLog a.steps - 3) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end

variable [Host] {rt : Runtime} {S Sb : Nat} {a : LayerArgs} {d i k : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {base : PackState}
  {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}

/-- The blocks but the next point's. -/
@[expose] def offPoint (P : Ptrs3) : List Region :=
  (P.toPtrs1.blocks ++ [(P.basis, 147456), (P.toField, 147456), (P.polys, 38400), (P.sums, 24)]) ++ [(P.bound, 48), (P.eval, 442368), (P.split, 115200), (P.consts, 38400)]

omit [Host] in
theorem blocks_split (P : Ptrs3) (n : Nat) : P.blocks n =
    (P.toPtrs1.blocks ++ [(P.basis, 147456), (P.toField, 147456), (P.polys, 38400), (P.sums, 24)]) ++ (P.point, 24 * n) :: [(P.bound, 48), (P.eval, 442368), (P.split, 115200), (P.consts, 38400)] := by
  simp [Ptrs3.blocks, Ptrs2.blocks]

/-- What the call of `bind` keeps of the run's own memory. -/
theorem bind_keep (he : LEntry (a.call rt S m0)) {m : MachineData} (R : LRun (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ m)
    (hA : ∀ b ∈ offPoint P, Apart b.1 b.2 P.point (24 * a.claim.point.length)) {q : BitVec 64}
    (hq : (∃ b ∈ offPoint P, InRange b.1 b.2 q) ∨ InRegions (scratchBlocks a.table a.pads) q) :
    KeepBut (a.call rt S m0) σ m.dmem (InRegions (pv.block 1 ++ [(P.point, 24 * a.claim.point.length)])) (InRange (a.call rt S m0).ps psSize) q := by
  have hpt : (P.point, 24 * a.claim.point.length) ∈ P.blocks a.claim.point.length := by rw [blocks_split]; simp
  have hsub : ∀ b ∈ offPoint P, b ∈ P.blocks a.claim.point.length := fun b hb ↦ by
    rw [blocks_split]
    unfold offPoint at hb
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    tauto
  have hpv : ∀ {q}, InRegions (pv.block 1) q → InRegions (hT (a.call rt S m0) pv).blocks q := fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_left _ (List.mem_append_left _ hb), hin⟩
  have split : ∀ {q}, InRegions (pv.block 1 ++ [(P.point, 24 * a.claim.point.length)]) q → InRegions (pv.block 1) q ∨ InRange P.point (24 * a.claim.point.length) q := fun ⟨b, hb, hin⟩ ↦
    (List.mem_append.mp hb).imp (fun h ↦ ⟨b, h, hin⟩) fun h ↦ List.mem_singleton.mp h ▸ hin
  rcases hq with ⟨b, hb, hq⟩ | hq
  · have hoff := R.blOff b (hsub b hb) q hq
    exact ⟨R.block_keep he (hsub b hb) hq, fun h ↦ (split h).elim (fun h ↦ hoff.2.2 (hpv h)) (R.apart_byte (hsub b hb) hpt (hA b hb) hq), hoff.2.1⟩
  · have hr : InRegions (a.call rt S m0).rs q := out_rs (.inr hq)
    have hps := R.obj_ps he (.inr hr)
    exact ⟨R.scratch_keep he hq, fun h ↦ (split h).elim (fun h ↦ hps (.inr (hpv h))) fun h ↦ (R.block_off he hpt h).2.2 hr, fun h ↦ hps (.inl h)⟩

/-- **The round's polynomial is sent and its challenge drawn.** -/
theorem CoefCut.step (hbind : BindAt rt Sb) (hSb : bindStack Sb ≤ 32760) (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (hF : Fits a) {st : MachineState}
    (H : CoefCut rt S a d i m0 lines P h x base tw ts padsW pads sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 6702)) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 6709) ∧ ∃ ch sp' pf' pv' σ', RoundCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp' pf' pv' σ' st'.data) ∨
      LayerRefused k st st') st := by
  set c := a.call rt S m0 with hc
  set n := a.claim.point.length with hn
  have hM := H.model
  have hpt : (P.point, 24 * n) ∈ P.blocks n := by rw [blocks_split]; simp
  refine H.pt.walkF hp he hpc 6709 (rs := []) biRun rfl (by decide) trivial (by simp) trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  obtain ⟨hs1, hs2⟩ := W.stop
  have K1 := H.held.lst he H.pt.run (fun _ h ↦ h) L1 (by decide) fun _ h _ ↦ h
  have F1 : Same (FrB m0 (quadR ++ [(384, 392), (96, 104), (1312, 1384)])) st.data.dmem s1.data.dmem := L1.sameFr (c := c) rfl (by decide)
  have hlen : (coefsW a i x.s tw padsW (x.value a.claim)).length = 3 := coefsW_length ..
  have lfe : ∀ o, lf m0 o = c.l + BitVec.ofNat 64 (o + 16) := lf_eq c
  have hcf : BytesAt s1.data.dmem (c.l + BitVec.ofNat 64 1328) ((coefsW a i x.s tw padsW (x.value a.claim)).flatMap E.toBytes) := by
    refine elemsAt_bytes.mp ?_
    rw [hlen, ← lfe 1312]
    exact elemsSame F1 H.coefs fun j hj ↦ by rw [lf_add]; exact ⟨(1312, 1384), by simp, 1312 + j, by omega, by simp only; omega, rfl⟩
  have hrs := hM.len
  have hi := H.range.2
  have hpb : BytesAt s1.data.dmem P.point (x.rs.flatMap E.toBytes) := elemsAt_bytes.mp K1.words3.rs
  have V1 : WordAt s1.data.dmem (c.l + BitVec.ofNat 64 1448) 8 n := lfe 1432 ▸ K1.words3.pointCap
  have V2 : WordAt s1.data.dmem (c.l + BitVec.ofNat 64 1448 + 8#64) 8 P.point.toNat := by
    rw [← lfe 1432, show lf m0 1432 + 8#64 = lf m0 1440 from lf_add m0 1432 8]; exact K1.words3.point
  have V3 : WordAt s1.data.dmem (c.l + BitVec.ofNat 64 1448 + 16#64) 8 x.rs.length := by
    rw [← lfe 1432, show lf m0 1432 + 16#64 = lf m0 1448 from lf_add m0 1432 16]; exact K1.words3.nRs
  have hperm : (P.blocks n).Perm ((P.point, 24 * n) :: offPoint P) := by rw [blocks_split]; exact List.perm_middle
  have hA0 := List.rel_of_pairwise_cons (p1.run.perm hperm).blApart
  have hA : ∀ b ∈ offPoint P, Apart b.1 b.2 P.point (24 * n) := fun b hb ↦ (hA0 hb).symm
  have hno : (P.point, 24 * n) ∉ offPoint P := fun hb ↦ by
    have := hA0 hb
    unfold Apart at this
    simp only at this
    omega
  have hsub : (offPoint P).Sublist (P.blocks n) := by
    rw [blocks_split]
    exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self ..)
  have hpl := at_sent hM.drive
  refine p1.run.bind (S := Sb) hbind hSb he p1.rsp p1.df hs1 (oo := 1696) (oc := 1328) (ov := 1904) (op := 1448) (cap := n) ((W.regs (.rdi, .reg .r12) (by simp [toBI])).trans (H.regs.r12.trans (lfe 1680)))
    ((W.regs (.rsi, fL 592) (by simp [toBI])).trans (fL_eval (c := c) H.held.words0.ps)) ((W.regs (.rdx, .ptr 0 (.ofNat 1328)) (by simp [toBI])).trans (ev_ptr0 1328))
    ((W.regs (.rcx, .ptr 0 (.ofNat 1904)) (by simp [toBI])).trans (ev_ptr0 1904)) ((W.regs (.r8, .ptr 0 (.ofNat 1448)) (by simp [toBI])).trans (ev_ptr0 1448))
    (by decide) (by decide) hlen hcf (by have := hF.point; omega) (by omega) hpt ⟨V1, V2, V3⟩ hpb (at_ground hM.drive hF.ground) (by have := hF.proof; have := hF.point; omega) hsub hno
    (fun st' h1 h2 ↦ .done _ (.inr (.inl (stop_sub (mem_subs bind_site bind_named) W.reach hs1 h2 h1))))
    fun st' σ' pv' r v sp2 pf2 h1 h2 hdr R2 L2 hbo hbv hw2 hb2 ↦ ?_
  have R2 := R2.perm hperm.symm
  have at1 : AtCall k c lines (P.blocks n) sp pf pv σ bindLabel 6709 s1 := ⟨p1, hs1, hs2⟩
  have q := at1.back he h1 h2 L2 (fun q hq ↦ by
    rcases hq with ⟨b, hb, hin⟩ | hq
    · rcases List.mem_append.mp hb with hb | hb
      · exact ps_stk he p1.run (.inl ⟨b, hb, hin⟩)
      · rw [List.mem_singleton.mp hb] at hin
        exact (p1.run.block_off he hpt hin).1
    · exact ps_stk he p1.run (.inr hq)) R2
  obtain ⟨hd2, rfl⟩ := hM.bound hi hdr
  have keep : ∀ q, (∃ b ∈ offPoint P, InRange b.1 b.2 q) ∨ InRegions (scratchBlocks a.table a.pads) q → st'.data.dmem.get? q = s1.data.dmem.get? q := fun q hq ↦ (L2.keep q (bind_keep he p1.run hA hq)).1
  have scr : ∀ {q}, ObjB a P h tw q → (∃ b ∈ P.blocks n, InRange b.1 b.2 q) ∨ InRegions (scratchBlocks a.table a.pads) q := fun {q} hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl hq
    · refine .inr ⟨_, List.mem_cons_self .., ?_⟩
      obtain ⟨h1, h2⟩ := K1.rows_in
      obtain ⟨h3, h4⟩ := h2 h
      obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hq
      rw [h3, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_at (show _ < 8 * a.table.2 by omega)
    · refine .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
      show InRange a.pads.1 (8 * a.pads.2) q
      rw [K1.sizes.2]
      exact hq
  have notB : ∀ {q}, InRange (half a h).1 (38400 * tw.layout.len) q ∨ InRange a.pads.1 76800 q → InRegions (scratchBlocks a.table a.pads) q := fun {q} hq ↦ by
    rcases scr (P := P) (tw := tw) (h := h) (.inr hq) with ⟨b, hb, hin⟩ | h'
    · rcases hq with hq | hq
      · refine ⟨_, List.mem_cons_self .., ?_⟩
        obtain ⟨h1, h2⟩ := K1.rows_in
        obtain ⟨h3, h4⟩ := h2 h
        obtain ⟨j, hj, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hq
        rw [h3, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_at (show _ < 8 * a.table.2 by omega)
      · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
        show InRange a.pads.1 (8 * a.pads.2) q
        rw [K1.sizes.2]
        exact hq
    · exact h'
  have F2 : Same (FrB m0 (bindFr ++ quadR ++ [(384, 392), (96, 104)])) s1.data.dmem st'.data.dmem := L2.sameFr (c := c) rfl (by decide)
  have hv : ElemAt st'.data.dmem (lf m0 1888) ((nextSt x r).value a.claim) := by rw [lfe 1888]; exact elemAt_bytes.mpr hbv
  have hl1 : (x.rs ++ [r]).length = x.rs.length + 1 := by simp
  have K2 := K1.bindTo (ch := r) (st' := packFold x.st r) (m' := st'.data) (by omega) (fun q hq ↦ F2 q (hq.mem fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)))
    (fun q ⟨b, hb, hq⟩ ↦ keep q (.inl ⟨b, by simp only [bindBl, offPoint, Ptrs1.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto, hq⟩))
    (fun q hq ↦ keep q (.inr (notB (.inl hq)))) (fun q hq ↦ keep q (.inr (notB (.inr hq))))
    (by show WordAt _ (lf m0 1432) 8 _; rw [lfe 1432]; exact hw2.1)
    (by show WordAt _ (lf m0 1440) 8 _; rw [show lf m0 1440 = lf m0 1432 + 8#64 from (lf_add m0 1432 8).symm, lfe 1432]; exact hw2.2.1)
    (by show WordAt _ (lf m0 1448) 8 _; rw [show lf m0 1448 = lf m0 1432 + 16#64 from (lf_add m0 1432 16).symm, lfe 1432, hl1]; exact hw2.2.2) (elemsAt_bytes.mpr hb2) hv
  have kr : ∀ r, calleeSaved r = true → (r, Sym.reg r) ∈ toBI.regs → reg st'.data r = reg st.data r := fun r h h' ↦ (h2 r h).trans (W.kept h')
  have Q2 := (H.quad.congr fun q hq ↦ F1 q (hq.mem fun _ h ↦ List.mem_append_left _ h)).congr fun q hq ↦ F2 q (hq.mem fun _ h ↦ List.mem_append_left _ (List.mem_append_right _ h))
  exact .done _ (.inl ⟨q.pc, r, sp2, pf2, pv', σ', {
    body := q.toBase.body
    range := H.range
    r12 := (kr .r12 rfl (by simp [toBI])).trans H.regs.r12
    r13 := fun q hq ↦ (kr .r13 rfl (by simp [toBI])).trans (H.regs.r13 q hq)
    r14 := (kr .r14 rfl (by simp [toBI])).trans H.regs.r14
    r15 := (kr .r15 rfl (by simp [toBI])).trans H.regs.r15
    words0 := K2.words0
    words1 := K2.words1
    words3 := K2.words3
    words4 := K2.words4
    round := ⟨fwSame F2 (by decide) (fwSame F1 (by decide) H.round.1), fwSame F2 (by decide) (fwSame F1 (by decide) H.round.2)⟩
    span := K2.span
    field := K2.field
    roundOk := K2.roundOk
    kappa := K2.kappa
    challenge := by rw [lfe 1680]; exact elemAt_bytes.mpr hbo
    value := K2.value
    bound := K2.bound
    table := K2.table
    quad := Q2
    quadLt := hM.quadLt
    before := ⟨hM.len, hM.rest⟩
    rep := hM.rep
    inv := hM.inv
    drive := hd2 }⟩)

end

#guard_axioms CoefCut.step

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
