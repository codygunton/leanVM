import ProverX64V3Clmul.Shim.ProveJoin.Rows.Reduction
import ProverX64V3Clmul.Shim.ProveJoin.Rows.StageEnds
import ProverX64V3Clmul.KeccakGkr.Prove.CallAt
import ProverX64V3Clmul.KeccakGkr.Prove.PoolAtCall
import ProverX64V3Clmul.KeccakGkr.Prove.LayeredShape
import ProverX64V3Clmul.KeccakGkr.Rows.Layer
import ProverX64V3Clmul.KeccakGkr.OpenFn.Contract
import ProverAsm.Model.KeccakGkr.Stage.OpenAt
import ProverAsm.Heavy

/-!
# `prove_layer` and `open` at their calls in `Witness::prove`, from their own contracts

- `layerAt_of`: the third part of C9.14 (`LayerTablesAndPass`) gives the contract of `prove_layer` at each of the twelve calls of a run from `KeccakCall`;
- `openAt_of`: the contract of `open` for its callers (`OpenAbortSpec`) gives it at the one call.

Each callee's entry holds there: the sizes of the claim and of the proof from the layers run so far (`Layered.shape`), the pool's state from the run (`RunT.poolReady`), the addresses of the linked file from `KeccakCall`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (psSize InRegions PsHeap VecHdr)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Contract.Prove.Cut (stageOf dtorsOf)
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target
open ProverAsm.Model.KeccakGkr.Stage (stageWitness stageLayer packLog packLog_spec stageWitness_shape instanceAt_new)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs LayerEntry LayerTablesAndPass layerCode layerStack openStack layerJobAllocs layerReturn_contract)
open ProverX64V3Clmul.KeccakGkr.OpenFn (OCall OEntry OpenFacts OpenAbortSpec)
open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Compile

section
variable [Host]

/-- **An end of a code whose callees register no destructor** is a refused allocation. -/
theorem stageStop_alloc {F : List Directive} {k lo hi : Nat} {a : Int64} {calls : List LibSite} {s0 st : MachineState} (hd : dtorsOf F lo hi = []) (hc : Aborts calls)
    (h : StageStop { stageOf F k lo hi with disps := [⟨a, calls⟩] } s0 st) : AllocAbort st := by
  cases h with
  | lib mem at_ _ => exact refusedExit_abort (sites_exit mem ▸ at_)
  | sub mem _ _ ends =>
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 mem
    exact ends.2
  | claim mem _ _ _ at_ =>
    obtain rfl := List.mem_singleton.1 mem
    obtain ⟨s, hs, _, -, -, -, he⟩ := at_
    exact hc s hs st he
  | record mem _ _ _ _ => exact absurd (show _ ∈ dtorsOf F lo hi from mem) (by rw [hd]; exact List.not_mem_nil)

omit [Host] in
theorem layer_dtors : dtorsOf layerCode 0 layerCode.length = [] := by decide +kernel

variable {rt : Runtime} {S S0 Sw off steps : Nat} {tb cell : BitVec 64} {col : Array K} {c : Call}

/-- **The sizes of the reduction's shape**: `packLog + 4` variables of steps, twelve rounds a segment. -/
theorem KeccakCall.shape (H : KeccakCall rt S tb cell off steps col c) : c.w.shape = ⟨packLog steps + 4, 12⟩ ∧ segN c = 1 ∧ ptLen c = packLog steps + 1 := by
  have h : c.w.shape = ⟨packLog steps + 4, 12⟩ := by rw [H.witness.1]; exact stageWitness_shape steps col _
  have hs : segN c = 1 := by
    unfold segN
    rw [h]
    exact (by decide : LeanVM.log2Ceil (24 / 12) = 1)
  have hi : c.output.instance.length = packLog steps + 4 := by rw [H.pre.inst, h]
  refine ⟨h, hs, ?_⟩
  have h1 := pointM_length H.pre
  have h2 : (segment c).length = segN c := length_sampledN _ _
  rw [← h1]
  unfold pointM
  rw [List.length_append, h2, hs, List.length_drop, hi]
  omega

/-- **The claim and the transcript before layer `i`** of the twelve, or at the call of `open`. -/
theorem KeccakCall.sizesAt (H : KeccakCall rt S tb cell off steps col c) {i : Nat} (hi : i ≤ 12) {cl : LeanVM.Protocol.Verifier.KeccakClaim} {sp : Sponge} {pf : List UInt8} (h : Layered c stageLayer i cl sp pf) :
    cl.point.length = packLog steps + 1 ∧ cl.weights.length = 1600 ∧ cl.mu.length = 16 ∧ sp.ground = none ∧ pf.length < 2 ^ 32 := by
  obtain ⟨_, hs, hw⟩ := H.column
  obtain ⟨e1, -, e3⟩ := H.shape
  have h59 : packLog steps + 4 < 59 := by have := H.pre.nLog59; rwa [e1] at this
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.shape H.witness.1 hs hw H.pre e3 H.weights H.ground (by rw [e1]; exact Nat.le_refl 12)
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hp := H.proof
  have hb : 24 * (4 * (packLog steps + 1) + 5 * LeanVM.Protocol.Verifier.keccakLocalBits + 50) ≤ 24 * 330 := by
    have : LeanVM.Protocol.Verifier.keccakLocalBits = 11 := rfl
    omega
  have := Nat.mul_le_mul hi hb
  omega

omit [Host] in
/-- A byte that the call only reads is none that the run may hand out. -/
theorem rd_not_prov [Kraken.Labels] (he : Entry c) {p : BitVec 64} (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) : ¬Prov c p := by
  obtain ⟨ho, -, -, -, hbl⟩ := he.rd p hp
  rintro (h | h | h | ⟨b, hb, hin⟩)
  · exact ho h
  · exact not_unm_of_isSome hm h
  · exact (he.rdX p hp).1 (.inl (.inr (.inr h)))
  · exact hbl ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩

/-- The pool at a state of the run, in the terms of the entry. -/
theorem KeccakCall.readyAt (H : KeccakCall rt S tb cell off steps col c) {lines : Nat → BitVec 64 × Nat} {bl : List TranscriptTier.Region} {pv : VecHdr} {σ : RtState} {sp : Sponge} {pf : List UInt8} {m : MachineData}
    (R : RunT c lines bl sp pf pv σ m) : PoolReady σ c.X.T c.X.p c.X.wp c.X.cell ⟨c.X.tbs, c.X.off, lines⟩ m.dmem := by
  obtain ⟨-, t2, t3⟩ := H.thread
  exact R.poolReady H.pre (by rw [t2, t3]; exact H.ready)

/-- The offset words of the file's `tls_index` structures, at a state of the run: no code writes them. -/
theorem KeccakCall.indexAt (H : KeccakCall rt S tb cell off steps col c) {lines : Nat → BitVec 64 × Nat} {bl : List TranscriptTier.Region} {pv : VecHdr} {σ : RtState} {sp : Sponge} {pf : List UInt8} {m : MachineData}
    (R : RunT c lines bl sp pf pv σ m) : ∀ l ∈ proveImageAll.tls, WordAt m.dmem (addrOf l + 8#64) 8 0 := fun l hl ↦ (H.index l hl).of_agree fun i hi ↦ by
  have hq : ProverAsm.Statement.Commit.X64.InRegions proveImageAll.fixed (addrOf l + 8#64 + BitVec.ofNat 64 i) := ⟨_, ProverAsm.Contract.Prove.EntryImage.tls_fixed hl, by
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_offset (show 8 + i < 16 by omega)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H.image.2 _ hq
  refine R.frame.2.2.2.1 _ ?_
  rintro (h | (((h | h | h) | h | h)) | (h | h) | h)
  · exact h2 h
  · exact h3 (by rw [← H.sizes.2]; exact h)
  · exact h5 h
  · exact h7 h
  · exact h6 ⟨_, List.mem_append_left _ (List.mem_append_left _ h.choose_spec.1), h.choose_spec.2⟩
  · exact h4 ⟨_, List.mem_cons_self .., h⟩
  · exact h7 (.inr (.inr h))
  · exact h6 ⟨_, List.mem_append_left _ (List.mem_append_left _ h.choose_spec.1), h.choose_spec.2⟩
  · exact not_unm_of_isSome h1 h

/-- **`prove_layer` at its calls**, from the whole layer's row. -/
theorem layerAt_of (hL : LayerTablesAndPass rt S0 Sw tb cell off) (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hS : keccakNeed S0 ≤ S) (hb : rt.budget = S0) (H : KeccakCall rt S tb cell off steps col c) : LayerAt c stageLayer := by
  intro lines bl pv σ Rd cl pb wb tb' pdb sp pf m R hr hrdx hRd hlay hsz hpre himg
  obtain ⟨e1, e2, e3⟩ := H.shape
  have he := H.pre
  have h3 : S0 + 122880 ≤ S := hS
  have h4 : c.S + 2000 = S := H.sizes.2
  obtain rfl : c.rt = rt := H.sizes.1
  have hd : (reg m .r8).toNat < 12 := by have := hpre.2.2.2.1; rwa [e1] at this
  obtain ⟨s1, s2, -, s4, s5⟩ := H.sizesAt (Nat.le_of_lt hd) hlay
  obtain ⟨k, hk⟩ := hB.list (_, layerCode) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 6) rfl, List.mem_of_getElem? (i := 34) rfl⟩)
  have h5 := (packLog_spec steps).1
  let a : LayerArgs := { steps := steps, col := col, fresh := fun _ ↦ 0, σ := σ, X := c.X, lines := lines, Rd := Rd, claim := cl, pb := pb, wb := wb, table := tb', pads := pdb, sponge := sp, proof := pf, openings := c.os, heap := hT c pv }
  have hw : a.witness = c.w := H.witness.1.symm
  have hE : LayerEntry c.rt c.S tb cell off a (reg m .r8).toNat m := {
    pre := by rw [hw]; exact hpre
    image := himg
    link := H.link
    index := H.indexAt R
    threads := fun i hi q hq ↦ H.threads i hi q hq
    step := ⟨by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], hd⟩
    column := H.column
    point := s1
    weights := s2
    reads := ⟨fun p hp ↦ have h := (hRd p).mp hp; R.mapped (rd_not_prov he h.1 h.2) h.2, by rw [hrdx]; exact (he.objs _ (List.mem_cons_self ..)).1, fun i hi ↦ by
      rw [hrdx]
      exact (hRd _).mpr ((he.objs _ (List.mem_cons_self ..)).2 i hi)⟩
    proof := s5
    ground := s4
    scratch := by
      obtain ⟨z1, z2, z3⟩ := hsz
      rw [e3] at z1
      rw [e2] at z2
      refine ⟨?_, z2, z3⟩
      show tb'.2 = _
      rw [z1, show packLog steps + 1 - 4 = packLog steps - 3 by omega]
      generalize 2 ^ (packLog steps - 3) = t
      omega
    ready := H.readyAt R
    inTask := H.inTask.1
    thread := H.thread
    dtpoff := H.dtpoff
    atexit := H.atexit }
  refine (layerReturn_contract hL hB hO hk (by show 108664 + S0 ≤ c.S; omega) hb hE).mono fun st ↦ Or.imp (fun h ↦ ⟨h.1, h.2.1, by have h := h.2.2; rw [hw] at h; exact h⟩) fun ⟨calls, ⟨ks, _, e⟩, h⟩ ↦
    stageStop_alloc layer_dtors (by rw [e]; exact aborts_codes fun _ ↦ aborts_allocs) h

/-- **`open` at its call**, from its contract for callers with a stack of at least `openStack` bytes. -/
theorem openAt_of (hO : ∀ N X, openStack S0 ≤ N → X.tbs 0 = tb → X.cell = cell → X.off = off → OpenAbortSpec rt N X) (hS : keccakNeed S0 ≤ S) (H : KeccakCall rt S tb cell off steps col c) : OpenAt c stageLayer := by
  intro lines bl pv σ Rd cl pb wb a sp pf m R hr hrdi hrsi hRd hbl hlay heq hai hpre himg
  obtain ⟨e1, e2, e3⟩ := H.shape
  have he := H.pre
  have h3 : S0 + 122880 ≤ S := hS
  have h4 : c.S + 2000 = S := H.sizes.2
  obtain rfl : c.rt = rt := H.sizes.1
  rw [e1] at hlay
  obtain ⟨s1, s2, s3, -, s5⟩ := H.sizesAt (Nat.le_refl 12) hlay
  have h5 := (packLog_spec steps).1
  have hsh : shM c = ⟨packLog steps + 4, 12⟩ := by unfold shM; rw [e1]
  have hbw : c.output.blockWeights.size = 4096 := by rw [he.bws, e1]; exact log2Ceil_slots_keccakDepth
  obtain ⟨b1, b2, blo, bb, bn, bS⟩ := he.rsp_toNat
  have hx := (rspOf c.m0).isLt
  have hn : c.n = c.S + 2000 := rfl
  have rm : (rspOf m).toNat = (rspOf c.m0).toNat - 2032 := by rw [hr]; bv_omega
  let o : OCall := { rt := c.rt, N := c.S - 32, σ := σ, X := c.X, lines := lines, Rd := Rd, P := packLog steps, col := c.committed, cl := cl, cW := fun i z ↦ (cwM c).getD (64 * i + z) 0, bW := fun i z ↦ c.output.blockWeights.getD (64 * i + z) 0, pb := pb, wb := wb, mv := a, ca := fa c 1048, ea := fa c 208, ia := fa c 592, sp := sp, pf := pf, os := c.os, h := hT c pv, m0 := m }
  -- The words of the arguments are in the frame, below its region.
  have harg : ∀ p, InRange o.argP 24 p → scratchRet c.m0 c.n p ∧ p.toNat < c.base.toNat + 8 := fun p hp ↦ by
    have e : o.argP.toNat = (rspOf c.m0).toNat - 2024 := by
      rw [show o.argP = rspOf m + BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by omega), rm]
      omega
    rw [NativeRustcX64.Sym.inRange_iff (by omega), e] at hp
    rw [he.stack_iff]
    omega
  have hE : OEntry o := {
    pre := by rw [show o.shape = shM c from hsh.symm]; exact hpre
    image := himg
    facts := {
      link := H.link
      index := H.indexAt R
      threads := fun i hi q hq ↦ H.threads i hi q (by rw [← H.thread.2.2]; exact hq)
      steps := h5
      column := by
        show c.committed.size = 64 * 2 ^ (packLog steps + 4)
        rw [he.block, e1]
        show 2 ^ (packLog steps + 4 + LeanVM.log2Ceil (25 * (24 / 12))) = _
        rw [show LeanVM.log2Ceil (25 * (24 / 12)) = 6 by decide, Nat.pow_add, Nat.mul_comm]
      point := s1
      weights := s2
      mu := s3
      eq := by
        show a.eq.size = 2 ^ (packLog steps + 4)
        rw [heq, eqM, ProverAsm.Mle.eqTable_size, he.inst, e1]
      inst := by
        have h := instanceAt_new (i := o.input) (committed := c.committed) (first := firstM c) (bw := c.output.blockWeights) h5 rfl hbw (fun i _ z _ ↦ by
          show _ = (cwM c).getD (64 * i + z) 0
          unfold cwM
          rw [hsh]
          rfl) fun _ _ _ _ ↦ rfl
        show ProverAsm.Model.KeccakGkr.Stage.InstanceAt o.input a.ai
        rw [hai, atM, hsh]
        exact h
      proof := s5
      room := by show 8520 ≤ c.S - 32; omega
      ready := H.readyAt R
      inTask := by show c.X.it = c.X.tbs 0 + _; rw [H.thread.1]; exact H.inTask.1
      argsTop := by show (rspOf m).toNat + 32 ≤ 2 ^ 64; omega
      args := fun p hp ↦ by
        obtain ⟨hs, hlt⟩ := harg p hp
        have hnp : ¬Prov c p := fun h ↦ he.prov_off h hs
        have hfa : ∀ i n, 8 ≤ i → i + n ≤ 2008 → ¬InRange (fa c i) n p := fun i n h1 h2 h ↦ by
          have e : (fa c i).toNat = c.base.toNat + i := toNat_add_ofNat _ _ (by omega)
          rw [NativeRustcX64.Sym.inRange_iff (by omega), e] at h
          omega
        refine ⟨fun h ↦ hnp (R.born (.inl h)), ?_, ?_, fun h ↦ ?_, R.stackX p (.inl hs), fun l hl i hi h ↦ ?_, fun h ↦ ?_⟩
        · rintro ⟨r, hr', hin⟩
          simp only [OCall.rs, List.cons_append, List.mem_cons, List.mem_append] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | hr'
          · rw [show o.out = reg c.m0 .rdi from hrdi] at hin
            obtain ⟨-, -, hap, -, -⟩ := he.apart3
            obtain ⟨i, hi, rfl⟩ := Prove.eq_add_of_inRange hin
            exact he.notStack_of_apart he.apart3.1 hap hi hs
          · exact hfa 1048 456 (by decide) (by decide) hin
          · exact hfa 208 24 (by decide) (by decide) hin
          · exact hfa 592 72 (by decide) (by decide) hin
          · exact hnp ((R.blocks r (hbl r (List.mem_append.mpr hr'.symm))).2 p hin)
        · rw [show o.ps = reg c.m0 .rdx from hrsi]
          exact fun h ↦ (he.psBytes_off (.inl h)).1 hs
        · exact (hT_blocks h).elim (fun h ↦ hnp (R.pvFrom p h)) fun h ↦ (he.psBytes_off (.inr h)).1 hs
        · exact he.rt.2.2.2.2.2 l hl i hi (by rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one h]; exact hs)
        · exact (H.image.2 p h).2.2.1 (by rw [← H.sizes.2]; exact hs) } }
  refine (hO (c.S - 32) c.X (by show 8520 + 32 + S0 ≤ _; omega) H.thread.1 H.thread.2.1 H.thread.2.2 o rfl rfl rfl hE).mono fun st ↦ Or.imp_left fun h ↦ ⟨h.1, h.2.1, ?_⟩
  have h := h.2.2
  rw [show o.shape = shM c from hsh.symm] at h
  exact h

end

end ProverX64V3Clmul.Shim.ProveJoin.Rows

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.layerAt_of
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.Rows.openAt_of
