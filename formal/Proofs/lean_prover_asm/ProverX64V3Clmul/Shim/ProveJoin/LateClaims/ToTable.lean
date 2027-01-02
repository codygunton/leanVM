import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Start
import ProverAsm.Bus.X64.BodyKit.EqAbort
import ProverAsm.Heavy

/-!
# From the table sumcheck's return to the table of the seven challenges

`draw_use`: what the draws ask, from the cut and the library. `to_table`: 5290 to 5585, the drops and the draws one after the other.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Statement hiding WordAt
open ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home OwnSame own_nodup own_live inRange_lt' clear RoAt OffPool)
open ProverAsm.Statement.TranscriptTier (FsAt DuplexSpec rcSize)
open ProverX64V3Clmul.Mle.EvalPar (calleeStack)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.End (HeapBlock)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option maxRecDepth 2000

/-! ## What the draws ask -/

/-- The constants of `eq_table`, its job's vtable and its `tls_index` are in the file. -/
theorem eq_tables : ∀ t ∈ eqConsts, t ∈ proveImageAll.tables ∧ 0 < t.2.length := by decide +kernel
theorem eq_image : (∀ t ∈ eqConsts, t ∈ proveImageAll.tables ∧ 0 < t.2.length) ∧ (∀ v ∈ fillEqVtables, (v.1, vtableCall + 8) ∈ proveImageAll.reads ∧ (v.1, vtableCall, v.2) ∈ proveImageAll.slots) ∧ inTaskTlsIndexLabel ∈ proveImageAll.tls :=
  ⟨eq_tables, fun v hv ↦ call_vtables v (List.mem_append_right _ hv), call_tls.1⟩

theorem eqRo_fixed [Kraken.Labels] : ∀ r ∈ eqRo, r ∈ proveImageAll.fixed ∧ 0 < r.2 := by
  intro r hr
  obtain ⟨h1, h2, h3⟩ := eq_image
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨_, h, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact ⟨read_fixed (h2 v hv).1, Nat.succ_pos _⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨tls_fixed h3, show 0 < 16 by decide⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact ⟨table_fixed (h1 t ht).1, (h1 t ht).2⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own : List (BitVec 64 × Nat)} {δ : Nat} {m : MachineData}

/-- **What the draws ask**, at a cut. -/
theorem draw_use {Sw : Nat} (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own δ m) (B : BusCalls rt rt.budget Sw tb cell offS) (hS : rt.budget + 127424 ≤ S) (hT : FewThreads T') (hdu : DuplexSpec) :
    DrawUse rt S (calleeStack rt.budget) σ' T' pool' wp' tb cell sc' own (atEntry mx m) := by
  obtain ⟨-, -, -, -, -, -, mal, -, -, -, fre, -⟩ := B.contracts.1
  obtain ⟨h1, h2, h3⟩ := eq_image
  obtain ⟨_, _, _, _, hI⟩ := C.image
  have e1 : ProverAsm.Runtime.drainFrame = 128 := rfl
  have k : rt.budget ≤ calleeStack rt.budget ∧ 160 ≤ calleeStack rt.budget ∧ calleeStack rt.budget + 4504 ≤ S := by
    have h := ProverX64V3Clmul.Mle.EvalPar.calleeStack
    unfold calleeStack ProverX64V3Clmul.Mle.EvalPar.claimStack
    omega
  have F := eqRo_fixed
  have G := C.fixed_got F
  have hf := tls_fixed h3
  refine ⟨mal.up k.1, fre.up k.1, hdu, C.run_ro.round.1, C.run_ro.round.2, by rw [C.kept.tbs.2]; exact ProverAsm.Bus.X64.BodyKit.eq_table_abort B rfl, ⟨C.kept.tbs.1, ⟨C.task_dispatch, ?_, fun _ h ↦ (C.free_fixed (Cut.threadRo_fixed h)).task rfl⟩, C.image_ro F, fun q ⟨r, hr, hq⟩ ↦ C.fixed_pool ⟨r, (F r hr).1, hq⟩,
    fun t ht ↦ (G t ht).2, C.tables_at h1, fun v hv ↦ ?_, ?_, C.static_wrap Cut.pool_statics_mem.2.2 le_rfl, hT⟩, k.2.1, k.2.2⟩
  · obtain ⟨c, hc, hq⟩ := Cut.task_cell (tb := tb)
    exact gotApart_byte (hI.held.cellsGot c hc) hq
  · exact ⟨C.file.slot (v.1, vtableCall, v.2) (h2 v hv).2, C.link.noWrap (addrOf v.1, vtableCall + 8) (List.mem_append_left _ (read_fixed (h2 v hv).1))⟩
  · exact ⟨fun i hi ↦ (C.free_fixed ⟨_, hf, inRange_lt' hi⟩).map, C.link.noWrap _ (List.mem_append_left _ hf), (LoaderAt.of_same (m' := m) hI.loader fun r hr q hq ↦ C.kept.image.same q ⟨r, hr, hq⟩).tls _ h3⟩

end

/-! ## The way to 5585 -/

/-- A word copied from `a` to `b`. -/
theorem WordAt.of_bytes {d d' : DataMem} {a b : BitVec 64} {n v : Nat} (h : ProverAsm.Runtime.WordAt d a n v) (hs : ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : ProverAsm.Runtime.WordAt d' b n v :=
  wordAt_of_digits (h.2 ▸ wordOf_lt_pow _ _ _) fun i hi ↦ (hs i hi).trans (h.byte hi)

/-- The label before the draws. -/
theorem okLab : walkOkJ jumps [5423] (tm 5422 0 [] []) [here 5423 [] [] [] []] = true := by decide +kernel

/-- The ranges of the frame that the code writes from 5290 to 5585. -/
abbrev tableL : List (Nat × Nat) := movedL ++ drawL

/-- **The sponge in the frame**, where the code wrote none of it. -/
theorem fs_same {m0 : MachineData} {L : List (Nat × Nat)} {d d' : DataMem} {sp : Sponge} (h : FsAt d (fr m0 960) sp) (hs : FrSame m0 L d d') (hc : clear L 960 240 = true) : FsAt d' (fr m0 960) sp :=
  let ⟨B, hB, hat⟩ := h
  ⟨B, hB, fun i hi ↦ (hs.byte hc (by omega) (by rwa [ProverAsm.Transcript.X64Tier.stateBytes_length hB] at hi)).trans (hat i hi)⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own1 o1 : List (BitVec 64 × Nat)} {cd : Nat} {st : MachineState} {R : MachineState → Prop} {x : ProverAsm.Statement.Input} {v : LateVals} {sp : Sponge} {bytes : List UInt8}
  {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb cb : BitVec 64} {cap : Nat} {b : LiveBlocks} {bs ea eb : List (Option (BitVec 64 × Nat))} {oa ob : Option (BitVec 64 × Nat)} {p sl ca pa ce pb : BitVec 64} {zs : Nat}

/-- **The code is at 5585**, in the state `st'`, `d1` the memory at the table sumcheck's return: the draws are made, the table of the seven is at `buf`, the bus's result is at 320 and the tables' claims, whose array is at `t0`, at 816. -/
structure AtTable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (own1 o1 : List (BitVec 64 × Nat)) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (k : Nat) (s0 : MachineState)
    (d1 : DataMem) (sp : Sponge) (cb : BitVec 64) (cap : Nat) (t0 buf : BitVec 64) (σ' : RtState) (st' : MachineState) : Prop where
  here : Here rt S σ T pool wp tb cell sc own1 own1 m0 lines k s0 tableL d1 5585 ((buf, 3072) :: (cb, 56 * cap) :: o1) ((cb, 56 * cap) :: o1) σ' st'
  rbx : reg st'.data .rbx = t0
  array : ProverAsm.Runtime.WordAt d1 (fr m0 1720) 8 t0.toNat
  first : BytesAt st'.data.dmem (fr m0 928) (drawAt sp 0).toBytes
  tag : ProverAsm.Runtime.WordAt st'.data.dmem (fr m0 1344) 8 128
  ptr : ProverAsm.Runtime.WordAt st'.data.dmem (fr m0 1352) 8 buf.toNat
  len : ProverAsm.Runtime.WordAt st'.data.dmem (fr m0 1360) 8 128
  table : EsAt st'.data.dmem buf (eqTable (sevenAt sp)).toList
  sponge : FsAt st'.data.dmem (fr m0 960) (drawn sp 8)
  bus : ∀ i < 120, st'.data.dmem.get? (fr m0 (320 + i)) = d1.get? (fr m0 (480 + i))
  tables : ∀ i < 24, st'.data.dmem.get? (fr m0 (816 + i)) = d1.get? (fr m0 (1712 + i))
  emptyA : EmptyAt st'.data.dmem m0 1848
  emptyB : EmptyAt st'.data.dmem m0 1872

/-- **From the table sumcheck's return to the table of the seven challenges.** -/
theorem to_table (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own1 0 st.data) (hpl : Placed peCode cd) (U : DrawUse rt S Sr σ' T' pool' wp' tb cell sc' own1 (atEntry mx st.data)) (hpc : st.pc = Host.addrOf (cd + 5290))
    (hp : own1.Perm (blocksOf bs ++ (p, 576) :: (sl, zs) :: (blocksOf ea ++ (oa.toList ++ (blocksOf eb ++ (ob.toList ++ (cb, 56 * cap) :: o1)))))) (h14 : reg st.data .r14 = p) (D : Dropped st.data.dmem (atEntry mx st.data) bs p sl ca pa ea oa ce pb eb ob)
    (H1 : Held1 x T' mx v sp bytes σ' own1 o1 q stack bufs zb cb cap b st.data) (stop : ∀ st', Refused cd st st' → R st')
    (cont : ∀ st' σ'' lines t0 buf, AtTable rt S σ' T' pool' wp' tb cell sc' own1 o1 (atEntry mx st.data) lines cd st st.data.dmem sp cb cap t0 buf σ'' st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := C.home
  have hSr : Sr + 2888 + 112 ≤ S := by have := U.room; omega
  have K := (C.start).perm hp.symm
  obtain ⟨h, ⟨hg, pv, hT, -⟩, -⟩ := H1.transcript
  have hT : FsAt st.data.dmem (fr (atEntry mx st.data) 960) sp := hT.1
  obtain ⟨t0, ⟨cap6, -, tv2, tv3, -⟩, -⟩ := H1.tables
  have a0 : ProverAsm.Runtime.WordAt st.data.dmem (fr (atEntry mx st.data) 1720) 8 t0.toNat := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt tv2
    rwa [show off (xf mx 1712) 8 = fr (atEntry mx st.data) 1720 from (xf_add mx 1712 8).symm] at this
  have a1 : ProverAsm.Runtime.WordAt st.data.dmem (fr (atEntry mx st.data) 1728) 8 6 := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt tv3
    rwa [show off (xf mx 1712) 16 = fr (atEntry mx st.data) 1728 from (xf_add mx 1712 16).symm] at this
  refine drop_inputs H hpl U.free hSr (bs := bs) (L := []) (d0 := st.data.dmem) D.twelve D.inputs ⟨hpc, K, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, .refl _⟩ h14 fun s1 σ1 h1 b1 ↦ ?_
  refine drop_columns H hpl U.free hSr h1 b1 D.slices D.first D.second fun s2 σ2 h2 m2 t2 e2 e2' ↦ ?_
  refine go H hpl h2.kept okLab [] 0 rfl rfl h2.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h2.reach trivial trivial rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun s3 G3 K3 ↦ ?_, trivial⟩
  have h3 := h2.leaf H (fun _ h ↦ h) G3 K3 rfl rfl
  have f23 : FrSame (atEntry mx st.data) [] s2.data.dmem s3.data.dmem := FrSame.mono G3.frame rfl
  have mv : ∀ {o : Nat} {w : Nat}, o + 8 ≤ 24 → ProverAsm.Runtime.WordAt st.data.dmem (fr (atEntry mx st.data) (1712 + o)) 8 w → ProverAsm.Runtime.WordAt s3.data.dmem (fr (atEntry mx st.data) (816 + o)) 8 w := fun {o w} ho hw ↦
    f23.word rfl (by omega) (WordAt.of_bytes hw fun i hi ↦ by
      rw [← fr_add, ← fr_add, Nat.add_assoc, Nat.add_assoc]; exact t2 _ (by omega))
  refine draws H hpl U h3.rebase hg (fs_same hT h3.frame rfl) (mv (o := 16) (by omega) a1) (mv (o := 8) (by omega) a0) stop fun s4 σ4 lines buf h4 c1 c2 c3 c4 c5 c6 c7 ↦ cont s4 σ4 lines t0 buf ?_
  refine ⟨⟨h4.pc, h4.kept, frSame_add (h3.frame.mono (L' := tableL) rfl) h4.frame rfl, h3.same.trans h4.same, h4.reach⟩, c1, a0, c2, c3, c4, c5, c6, c7, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
  · exact (h4.frame _ (by omega) (by simp; omega)).trans ((f23 _ (by omega) fun _ h ↦ absurd h List.not_mem_nil).trans (m2 i hi))
  · exact (h4.frame _ (by omega) (by simp; omega)).trans ((f23 _ (by omega) fun _ h ↦ absurd h List.not_mem_nil).trans (t2 i hi))
  · have w : ∀ {o v : Nat}, clear drawL o 8 = true → o + 8 ≤ 2888 → ProverAsm.Runtime.WordAt s2.data.dmem (fr (atEntry mx st.data) o) 8 v → ProverAsm.Runtime.WordAt s4.data.dmem (fr (atEntry mx st.data) o) 8 v := fun hc ho hw ↦ h4.frame.word hc ho (f23.word rfl ho hw)
    exact ⟨w rfl (by omega) e2.1, w rfl (by omega) e2.2.1, w rfl (by omega) e2.2.2⟩
  · have w : ∀ {o v : Nat}, clear drawL o 8 = true → o + 8 ≤ 2888 → ProverAsm.Runtime.WordAt s2.data.dmem (fr (atEntry mx st.data) o) 8 v → ProverAsm.Runtime.WordAt s4.data.dmem (fr (atEntry mx st.data) o) 8 v := fun hc ho hw ↦ h4.frame.word hc ho (f23.word rfl ho hw)
    exact ⟨w rfl (by omega) e2'.1, w rfl (by omega) e2'.2.1, w rfl (by omega) e2'.2.2⟩

end

#guard_axioms draw_use
#guard_axioms to_table

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
