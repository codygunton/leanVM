module

public import ProverAsm.Bus.X64.Table.Prove.Evals.TaskSet
public import ProverAsm.Bus.X64.BodyKit.MleTask
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Evals.Walks
import all ProverAsm.Bus.X64.Table.Prove.Evals.Walks
import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The values of a table's columns by the thread itself (5264 to 5302)

With one thread or one column the thread calls `mle_eval` on each column and stores the value.

- `Ser j`: the head of the loop, `j` values stored.
- `turn`: one column. `serial`: the whole way, to the cut. An allocation of `mle_eval` may be refused.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Evals

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Commit.MleEvalPar (mleValue)
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Column `t` of the input's table. -/
abbrev colOf (c : TCall) (i t : Nat) : List K := (inp c i).cols.getD t []

/-- The address of its words. -/
abbrev colP (c : TCall) (i t : Nat) : BitVec 64 := (c.a.bufs.getD i default).cols.getD t 0

/-- Its value. -/
abbrev valOf (c : TCall) (d : Driver) (i t : Nat) : E := mleValue (colOf c i t) (pointOf c d i)

/-- **The head of the thread's loop**, the first `j` values stored. -/
structure Ser [Host] (c : TCall) (i j : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (evp : BitVec 64) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  busy : Busy c i σ' lines P d res cb evp sp bytes pv m
  r13 : reg m .r13 = BitVec.ofNat 64 i
  rcx : reg m .rcx = tf c.m0 1536
  r14 : reg m .r14 = BitVec.ofNat 64 j
  r15 : reg m .r15 = BitVec.ofNat 64 (16 * j)
  r12 : reg m .r12 = BitVec.ofNat 64 (24 * j)
  head : FW c (clr (itOf c) m) 384 (tf c.m0 1536).toNat
  size : FW c (clr (itOf c) m) 192 (24 * ncols c i)
  vals : ∀ t < j, BytesAt (clr (itOf c) m).dmem (off evp (24 * t)) (valOf c d i t).toBytes

end

section
variable [Host] {c : TCall} {k i j Sm : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res evp : BitVec 64} {cb : List ClaimBufs} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {m m' : MachineData}

omit [Host] in
/-- Elements from their bytes, one by one. -/
public theorem es_each {dm : DataMem} {a : BitVec 64} : ∀ {xs : List E}, NoWrap a (24 * xs.length) → (∀ t (h : t < xs.length), BytesAt dm (off a (24 * t)) xs[t].toBytes) → Statement.Bus.EsAt dm a xs
  | xs, hn, h => ⟨hn, by
    induction xs generalizing a with
    | nil => exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    | cons x xs ih =>
      have h0 := h 0 (Nat.zero_lt_succ _)
      rw [Nat.mul_zero, show off a 0 = a from BitVec.add_zero a] at h0
      have hl : (a + BitVec.ofNat 64 24).toNat ≤ a.toNat + 24 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans (by omega)
      refine ProverAsm.Commit.X64.Finish.bytesAt_append h0 (ih (a := a + BitVec.ofNat 64 24) ?_ fun t ht ↦ ?_)
      · unfold NoWrap at hn ⊢
        rw [List.length_cons] at hn
        omega
      · have := h (t + 1) (Nat.succ_lt_succ ht)
        rw [show 24 * (t + 1) = 24 + 24 * t by omega, ← off_off] at this
        exact this⟩

/-- **The column** `t`: its entry of the slice, its words. -/
public theorem col_at (he : Entry c) (hi : i < 6) (ht : j < ncols c i) :
    NoWrap (sliceOf c i) (16 * ncols c i) ∧ UsizeAt c.m0.dmem (off (sliceOf c i) (16 * j)) (colP c i j).toNat ∧ UsizeAt c.m0.dmem (off (sliceOf c i) (16 * j + 8)) (colOf c i j).length ∧
      KsAt c.m0.dmem (colP c i j) (colOf c i j) ∧ (colOf c i j).length = 2 ^ (inp c i).tau ∧
      (sliceOf c i, 16 * ncols c i) ∈ inputs c ∧ (colP c i j, 8 * (colOf c i j).length) ∈ inputs c := by
  have hin := (he.pre.2.2.2.2.2.2.2.1 i hi).2.2.2.1.2.2.2.2
  have h6 := he.pre.2.2.2.2.2.1
  have h6' := he.pre.2.2.2.2.2.2.1
  obtain ⟨a1, a2, a3⟩ := hin
  obtain ⟨b1, b2, -, -, b3⟩ := a3 j ht
  have e : (inp c i).cols[j] = colOf c i j := by rw [colOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
  have hm : (c.a.bufs.getD i default, inp c i) ∈ c.a.bufs.zip c.a.ts := by
    rw [inp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; omega, List.getElem_zip⟩
  rw [e] at b2 b3
  have hl : (colOf c i j).length = 2 ^ (inp c i).tau := e ▸ (Entry.inp_sizes he hi).2.2.2 _ (List.getElem_mem ht)
  have hr : ∀ r : BitVec 64 × Nat, (r = (sliceOf c i, 16 * ncols c i) ∨ r ∈ ((c.a.bufs.getD i default).cols.zip (inp c i).cols).map fun x ↦ (x.1, 8 * x.2.length)) → r ∈ inputs c := fun r hr ↦
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hm, .tail _ (List.mem_append_right _ (List.mem_cons.mpr hr))⟩)
  refine ⟨a1, b1, b2, b3, hl, hr _ (.inl rfl), hr _ (.inr (List.mem_map.mpr ⟨(colP c i j, colOf c i j), ?_, rfl⟩))⟩
  refine List.mem_iff_getElem.mpr ⟨j, by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨a2 ▸ ht, ht⟩, ?_⟩
  rw [List.getElem_zip]
  exact Prod.ext (List.getElem_eq_getD _) e

/-- **What `mle_eval` reads is read-only data of the call or a held block**: its bytes are none of the runtime's, of the stack, of a GOT slot, or of `IN_TASK`. -/
public structure Rd (c : TCall) (σ' : RtState) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  wrap : NoWrap a n
  byte : ∀ q, InRange a n q → ¬ scratchRet c.m0 c.S q ∧ ¬ σ'.own q ∧ q ≠ itOf c ∧ (m.dmem.get? q).isSome
  got : GotApart a n

public theorem rd_ro (he : Entry c) (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own (clr (itOf c) m)) (hi : (m.dmem.get? (itOf c)).isSome) {r : BitVec 64 × Nat}
    (hr : r ∈ inputs c ++ consts) : Rd c σ' m r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → m.dmem.get? q = c.m0.dmem.get? q := by
  have key := fun q (hq : InRange r.1 r.2 q) ↦ (⟨he.ro.now H hk ⟨r, hr, hq⟩, (he.ro.free q ⟨r, hr, hq⟩).2.2.2⟩ : _ ∧ _)
  refine ⟨⟨(he.ro.off r hr).1, fun q hq ↦ ?_, (he.regions.entry (inputs_sub hr)).2.2⟩, fun q hq ↦ ?_⟩
  · obtain ⟨⟨-, a2, a3, -, -, a6⟩, a7⟩ := key q hq
    exact ⟨a6, a3, a7, by rwa [clr_some hi] at a2⟩
  · obtain ⟨⟨a1, -⟩, a7⟩ := key q hq
    exact (clr_off a7).symm.trans a1

public theorem rd_own (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own (clr (itOf c) m)) (hi : (m.dmem.get? (itOf c)).isSome) {b : BitVec 64 × Nat} (hb : b ∈ own) {n : Nat} (hn : n ≤ b.2) :
    Rd c σ' m b.1 n := by
  have hw := (own_live hk hb).2.1
  unfold NoWrap at hw
  have sub : ∀ q, InRange b.1 n q → InRange b.1 b.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hn
  refine ⟨by unfold NoWrap; omega, fun q hq ↦ ?_, fun l hl i hi' hx ↦ hk.run.1.2.2.2.1 b (hk.own.live b hb) l hl i hi' (sub _ hx)⟩
  have h1 := live_byte hk.la (hk.own.live b hb) (sub q hq)
  exact ⟨hk.own_stk H hb (sub q hq), h1.2, fun e ↦ hk.own_task H hb (by have := sub q hq; rwa [e] at this), by have := h1.1; rwa [clr_some hi] at this⟩

omit [Host] in
public theorem evals_tables : ∀ t ∈ ProverAsm.Contract.Commit.MleEvalPar.mleEvalTables, t ∈ tableRodata := by decide +kernel

/-- **The entry of `mle_eval`** for column `j`. -/
theorem mle_pre (he : Entry c) (H : HomeC c) {own : List (BitVec 64 × Nat)} (hk : KeptC c (depth c.m0 + 8) σ' lines own (clr (itOf c) m)) (hi : (m.dmem.get? (itOf c)).isSome) (hS : Sm + 3840 + 112 ≤ c.S)
    (h6 : i < 6) (hj : j < ncols c i) (hrun : transcriptRun (sentAt c.a i 0) c.a.ps.sponge = some (d, sp, bytes)) (hcb : 0 < c.a.n → (P.chi, 24 * c.a.n) ∈ own)
    (hchi : Statement.Bus.EsAt (clr (itOf c) m).dmem P.chi d.chi) (hdi : reg m .rdi = gf c.m0 1152) (hsi : reg m .rsi = colP c i j) (hdx : reg m .rdx = BitVec.ofNat 64 (colOf c i j).length) (hcx : reg m .rcx = P.chi)
    (h8 : reg m .r8 = BitVec.ofNat 64 (inp c i).tau) : ProverAsm.Contract.Commit.MleEvalPar.MleEvalTaskPre c.rt Sm σ' (colOf c i j) (pointOf c d i) m := by
  have hd := H.depth
  have hr0 := H.rsp
  have eB : LocalArea.bytes = 3840 := rfl
  have hsm := he.small
  obtain ⟨-, n1, htau, -⟩ := Entry.inp_sizes he h6
  have hpl := Entry.point_length he h6 hrun
  obtain ⟨-, -, -, hcol, hlen, -, hcm⟩ := col_at he h6 hj
  have hl63 : (colOf c i j).length < 2 ^ 64 := by rw [hlen]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have htS : Sm + (depth c.m0 + 8) ≤ c.S := by omega
  have V := Entry.siteHome he (v := (tableCollectVtableLabel, _)) (.tail _ (.tail _ (.head _)))
  have hcall := hk.rule H (by omega) (by omega)
  have hT := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rcol := rd_ro he H hk hi (r := (colP c i j, 8 * (colOf c i j).length)) (List.mem_append_left _ hcm)
  have hcon : ∀ t ∈ tableRegions ProverAsm.Contract.Commit.MleEvalPar.mleEvalTables, t ∈ inputs c ++ consts := fun t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, evals_tables u hu, rfl⟩))))
  have off : ∀ {a : BitVec 64} {n : Nat}, Rd c σ' m a n → 0 < n → OffStack m Sm a n := fun h h0 ↦
    offStack_of (m := clr (itOf c) m) H hk (by omega) htS h.wrap (fun q hq hx ↦ (h.byte q hq).1 (stk_ret H (hk.callee_ret H (by omega) htS hx))) fun e ↦ absurd e (by omega)
  have fr : ∀ q, InRange (gf c.m0 1152) 24 q → ∃ o < 24, q = gf c.m0 (1152 + o) := fun q hq ↦ ⟨_, hq, by rw [gf_add]; exact eq_add_off.symm⟩
  have fs : ∀ o < 24, scratchRet c.m0 c.S (gf c.m0 (1152 + o)) := fun o ho ↦ H.slot_stk (by omega)
  have g1 := H.gf_nat (o := 1152) (by omega)
  have fw : NoWrap (gf c.m0 1152) 24 := by unfold NoWrap; omega
  have ts : ∀ t ∈ ProverAsm.Contract.Commit.MleEvalPar.mleEvalRo m (colOf c i j).length (pointOf c d i).length, Rd c σ' m t.1 t.2 ∧ 0 < t.2 := fun t ht ↦ by
    have h0 : 0 < t.2 := of_decide_eq_true (List.mem_filter.mp ht).2
    refine ⟨?_, h0⟩
    rcases ProverAsm.Contract.Commit.MleEvalPar.mem_mleEvalRo ht with rfl | rfl | ht
    · rw [hsi]; exact rcol.1
    · simp only at h0
      rw [hcx]
      exact rd_own H hk hi (hcb (by omega)) (by simp only; omega)
    · exact (rd_ro he H hk hi (hcon t ht)).1
  refine ⟨hcall.2, hcall.1, hk.task_pre H hi V.got (by omega) htS, ?_, ?_, by rw [hlen, hpl], ?_, ?_, by omega, ?_, fun t ht ↦ ?_, ⟨⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun t ht ↦ ?_, fun t ht r hr ↦ ?_⟩⟩
  · rw [hsi]
    refine ⟨hcol.1, fun o ho ↦ ?_⟩
    have hlb : ((colOf c i j).flatMap K.toBytes).length = 8 * (colOf c i j).length := (flat_len _ 8 (fun _ ↦ rfl) _).symm
    exact (rcol.2 _ (inRange_lt' (by rw [← hlb]; exact ho))).trans (hcol.2 o ho)
  · rw [hdx, ofNat_word hl63]
  · rw [hcx]
    have hes := (es_take hchi (inp c i).tau).2
    refine fun o ho ↦ ?_
    have hlb : ((pointOf c d i).flatMap E.toBytes).length = 24 * (pointOf c d i).length := (flat_len _ 24 (fun _ ↦ rfl) _).symm
    have hr := rd_own H hk hi (hcb (by rw [hlb] at ho; omega)) (n := 24 * (pointOf c d i).length) (by simp only; omega)
    exact (clr_off (hr.byte _ (inRange_lt' (by rw [← hlb]; exact ho))).2.2.1).symm.trans (hes o ho)
  · rw [h8, hpl, ofNat_word (by omega)]
  · rw [hdi]
    intro o ho
    have := hk.stk_map H (q := gf c.m0 1152 + BitVec.ofNat 64 o) (by rw [← gf_add]; exact fs o ho)
    rwa [clr_some hi] at this
  · obtain ⟨⟨b1, b2⟩, b3, b4, -⟩ := hT.1 t (evals_tables t ht)
    have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions ProverAsm.Contract.Commit.MleEvalPar.mleEvalTables := List.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨r1, r2⟩ := rd_ro he H hk hi (hcon _ hr)
    have hp : 0 < t.2.length := (by decide +kernel : ∀ t ∈ ProverAsm.Contract.Commit.MleEvalPar.mleEvalTables, 0 < t.2.length) t ht
    exact ⟨⟨fun o ho ↦ (r2 _ (inRange_lt' ho)).trans (b1 o ho), b2⟩, fun o ho ↦ (r1.byte _ (inRange_lt' ho)).2.2.2, b4, (off r1 hp).2⟩
  · rw [List.mem_singleton.mp hr, hdi]
    have h2 : (rspOf m).toNat = (rspOf c.m0).toNat - (depth c.m0 + 8) := by rw [show rspOf m = rspOf (clr (itOf c) m) from rfl, hk.rsp, H.sub (by omega)]
    refine ⟨⟨fw, ?_⟩, fun o ho hx ↦ ?_, fun l hl o ho hx ↦ ?_⟩
    · have e : (rspOf m - BitVec.ofNat 64 Sm).toNat = (rspOf m).toNat - Sm := by
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold Apart
      rw [e, g1, h2]
      omega
    · rw [ProverAsm.Statement.Commit.off, ← gf_add] at hx
      exact hk.stk_rt H (fs o ho) (.inl hx)
    · obtain ⟨o', h3, e⟩ := fr _ hx
      exact H.rt.2.2.2.2.2 l hl o ho (e ▸ fs o' h3)
  · obtain ⟨h1, h0⟩ := ts t ht
    exact ⟨off h1 h0, fun o ho ↦ (h1.byte _ (inRange_lt' ho)).2.1, h1.got⟩
  · obtain ⟨h1, h0⟩ := ts t ht
    rw [List.mem_singleton.mp hr, hdi]
    exact ProverAsm.Runtime.Fragment.apart_of_disjoint h0 (Nat.succ_pos 23) h1.wrap fw fun q hq hq' ↦ by
      obtain ⟨o, ho, e⟩ := fr q hq'
      exact (h1.byte q hq).1 (e ▸ fs o ho)

omit [Host] in
/-- The blocks that the thread's loop leaves: all but the values' buffer. -/
public theorem keep_blocks {own : List (BitVec 64 × Nat)} (hn : own.Nodup) (ho : own = P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1) {b : BitVec 64 × Nat}
    (hb : b ∈ P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) : b ∈ own ∧ b ≠ (evp, 24 * ncols c i) := by
  subst ho
  refine ⟨mid_blocks hb, fun e ↦ ?_⟩
  subst e
  have hpm : (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1).Perm ((evp, 24 * ncols c i) :: (P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1)) := by
    simp only [evalBlocks, List.append_assoc]
    rw [← List.append_assoc, ← List.append_assoc (P.blocks c.a.n) (claimBlocks res cb) (pv.block 1)]
    exact List.perm_middle
  exact (List.nodup_cons.mp (hpm.nodup_iff.mp hn)).1 hb

omit [Host] in
theorem mle_site : (callsIn tableCode 0 tableCode.length).contains (5287, some ProverAsm.Contract.Commit.MleEvalPar.mleEvalLabel) = true := by set_option maxRecDepth 100000 in decide +kernel

omit [Host] in
theorem mle_label : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains ProverAsm.Contract.Commit.MleEvalPar.mleEvalLabel = true :=
  List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, List.contains_iff_mem.mp mle_site, rfl⟩, by decide +kernel⟩)

/-- **One column.** -/
theorem turn (he : Entry c) (hp : Placed tableCode k) (hmle : MleTaskSpec c.rt Sm) (hS : Sm + 3840 + 112 ≤ c.S) (hj : j < ncols c i) {s0 st : MachineState} (hpc : st.pc = Host.addrOf (k + 5274))
    (h : Ser c i j σ' lines P d res cb evp sp bytes pv st.data) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', TableRefused k s0 st' → R st')
    (cont : ∀ st' σ'', Reaches s0 st' → Ser c i (j + 1) σ'' lines P d res cb evp sp bytes pv st'.data → (st'.pc = Host.addrOf (k + 5274) ∧ j + 1 < ncols c i ∨ st'.pc = Host.addrOf (k + 5298) ∧ j + 1 = ncols c i) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H : HomeC c := he.home (by omega)
  have eB : LocalArea.bytes = 3840 := rfl
  have V := Entry.siteHome he (v := (tableCollectVtableLabel, _)) (.tail _ (.tail _ (.head _)))
  have hM := h.busy.mid
  have hi := hM.lt
  have kc := hM.keptC H
  have i0 := h.busy.some
  have hbp : reg st.data .rbp = rspOf c.m0 - 8#64 := hM.finals.body.rbp
  have hd := H.depth
  have hsm := he.small
  obtain ⟨n0, n1, htau, -⟩ := Entry.inp_sizes he hi
  obtain ⟨a1, a2, a3, -, -, hsl, -⟩ := col_at he hi hj
  obtain ⟨_, _, hdr⟩ := sentAt_driver hM.run
  obtain ⟨-, hl⟩ := he.sizes le_rfl hdr
  have w := fun {o v : Nat} (ho : o < 3833) (hw : FW c (clr (itOf c) st.data) o v) ↦ (frame_busy H ho).mp hw
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  -- The column's entry of the slice.
  obtain ⟨r1, r2⟩ := rd_ro he H kc i0 (r := (sliceOf c i, 16 * ncols c i)) (List.mem_append_left _ hsl)
  have a1' := a1
  unfold NoWrap at a1'
  have eseen : Seen c.S c.m0 st.data.dmem (off (sliceOf c i) (16 * j), 16) :=
    (⟨by simp only; omega, r1.wrap, fun o ho ↦ (r1.byte _ (inRange_lt' ho)).2.2.2, fun q hq ↦ (r1.byte q hq).1⟩ : Seen c.S c.m0 st.data.dmem (sliceOf c i, 16 * ncols c i)).part (by simp only; omega) (by decide)
  have word : ∀ o v, o + 8 ≤ 16 * ncols c i → UsizeAt c.m0.dmem (off (sliceOf c i) o) v → ByteWord st.data.dmem (off (sliceOf c i) o) 8 (BitVec.ofNat 64 v) := fun o v ho hv ↦
    .ofNat ((ProverAsm.Bus.X64.wordAt_of_usizeAt hv).of_agree fun t ht ↦ by
      have := r2 (off (sliceOf c i) o + BitVec.ofNat 64 t) (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by simp only; omega))
      exact this)
  let vs : List (BitVec 64) := [off (sliceOf c i) (16 * j), BitVec.ofNat 64 (16 * j), BitVec.ofNat 64 i, 0, 0, 0, evp, BitVec.ofNat 64 (ncols c i), BitVec.ofNat 64 j, colP c i j, BitVec.ofNat 64 (colOf c i j).length,
    BitVec.ofNat 64 (24 * j), sliceOf c i, P.chi, BitVec.ofNat 64 (inp c i).tau]
  have hrs1 : loopT.regions (gh c vs) = frameReg c.m0 :: [(off (sliceOf c i) (16 * j), 16)] := rfl
  have fp := fun (o : Nat) ↦ frame_ptr (k := k) (st := st) H hrs1 o
  refine busy_walk 2 H kc i0 hbp hp wLoop hrs1 ⟨eseen, trivial⟩ ⟨trivial, trivial⟩ (fun r hr ↦ by rw [hrs1] at hr; cases hr) hpc rfl
    ⟨h.r13, h.rcx.trans (fp 1536).symm, h.r14, h.r15, h.r12, trivial⟩
    ⟨frame_in H hrs1 (.of (w (by decide) hM.env.2.1) (congrArg BitVec.toNat (fp 640))), frame_in H hrs1 (.of (w (by decide) hM.env.2.2.1) (congrArg BitVec.toNat (fp 704))), frame_in H hrs1 (.of (w (by decide) hM.env.2.2.2) rfl),
      frame_in H hrs1 (.of (w (by decide) hM.clo.1) rfl), frame_in H hrs1 (.ofNat (w (by decide) hM.clo.2.1)), frame_in H hrs1 (.of (w (by decide) hM.clo.2.2.1) rfl), frame_in H hrs1 (.ofNat (w (by decide) hM.clo.2.2.2)), ?_, ?_, trivial⟩
    trivial ⟨?_, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, rfl, trivial⟩ hr
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 q1 k1 i1 s1 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 q1 k1 i1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord st.data.dmem (off (sliceOf c i) (16 * j) + BitVec.ofNat 64 0) 8 (colP c i j)
    rw [z0]
    have := word (16 * j) _ (by omega) a2
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · show ByteWord st.data.dmem (off (sliceOf c i) (16 * j) + BitVec.ofNat 64 8) 8 _
    have := word (16 * j + 8) _ (by omega) a3
    rwa [← off_off] at this
  · show BinOp.add.apply .W64 (sliceOf c i) (BitVec.ofNat 64 (16 * j)) = off (sliceOf c i) (16 * j) + BitVec.ofInt 64 0
    rw [add64, add_ofInt_zero]
  -- The bounds check.
  · have e := hl1.2.1.1
    change (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 (ncols c i))) = true at e
    rw [ult64, ofNat_word (by omega), ofNat_word (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at e
    exact absurd hj e
  have rg := fun {q v} (hx : wLoop.S1.reg q = some v) ↦ tmpl_reg hl1 hx
  have hchi1 : Statement.Bus.EsAt (clr (itOf c) st1.data).dmem P.chi d.chi :=
    chi_stay hM.finals.chi hl.le s1 fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
  have hpre := mle_pre (P := P) he H k1 i1 hS hi hj hM.run (fun hn ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨.tail _ (.head _), by simp only [decide_eq_true_eq]; omega⟩)))) hchi1
    ((rg (v := .ptr 0 1160) (by decide +kernel)).trans (fp 1152)) (rg (v := .var 28) (by decide +kernel)) (rg (v := .var 29) (by decide +kernel)) (rg (v := .var 32) (by decide +kernel)) (rg (v := .var 33) (by decide +kernel))
  have hrun := eventually_reaches (hmle σ' _ _ _ hpre)
  have est : (⟨st1.data, Kraken.label! ProverAsm.Contract.Commit.MleEvalPar.mleEvalLabel⟩ : MachineState) = st1 := by
    have := hl1.2.2.1
    cases st1
    exact congrArg _ this.symm
  rw [est] at hrun
  refine hrun.bind fun st2 ⟨hst, q2⟩ ↦ ?_
  rcases hst with ⟨hpc2, hsp2, σ2, hpost, hgift, hlive, hdf, hh, hval⟩ | hst
  swap
  · refine .done _ (stop _ (refused_sub mle_label q1 hl1.2.2.1 q2 ?_))
    exact .of_raw hst.1 hst.2.1 hst.2.2
  have hdi : reg st1.data .rdi = gf c.m0 1152 := (rg (v := .ptr 0 1160) (by decide +kernel)).trans (fp 1152)
  rw [hdi] at hpost hval
  obtain ⟨k2, i2, sv, f2, b2, o2⟩ := task_call H k1 i1 V.got (by omega) (show 1152 + 24 ≤ LocalArea.bytes by omega) hpost hgift hlive hdf hh hsp2
  have s2 : Stay c [(1152, 1176)] _ (clr (itOf c) st1.data) (clr (itOf c) st2.data) := ⟨sv .rbp rfl, f2, b2, o2⟩
  have s12 := s1.trans s2 fun _ h ↦ h
  have hpc2' : st2.pc = Host.addrOf (k + 5288) := hpc2.trans hl1.2.2.2
  have hM2 := hM.stay he H s12 k2 fun _ hb ↦ mid_blocks hb
  have hbp2 : reg st2.data .rbp = rspOf c.m0 - 8#64 := hM2.finals.body.rbp
  have hw384 : FW c (clr (itOf c) st2.data) 384 (tf c.m0 1536).toNat := s12.word (os := [384]) (by decide) (by decide) h.head
  have w2 := fun {o v : Nat} (ho : o < 3833) (hw : FW c (clr (itOf c) st2.data) o v) ↦ (frame_busy H ho).mp hw
  -- The value.
  have hg : (gf c.m0 1152).toNat = (rspOf c.m0).toNat - depth c.m0 + 1152 := H.gf_nat (by omega)
  have hr0 := H.rsp
  obtain ⟨x0, x1, x2⟩ := ProverX64V3Clmul.Mle.MleEval.eAt_of_bytes (show NoWrap (gf c.m0 1152) 24 by unfold NoWrap; omega) hval
  -- The value's place.
  have hevo : (evp, 24 * ncols c i) ∈ P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hevs := own_seen H k2 hevo
  have hew := hevs.noWrap
  unfold NoWrap at hew
  simp only at hew
  have place : Seen c.S c.m0 st2.data.dmem (off evp (24 * j), 24) := (⟨hevs.pos, hevs.noWrap, fun o ho ↦ by have := hevs.map o ho; rwa [clr_some i2] at this, hevs.stack⟩ : Seen c.S c.m0 st2.data.dmem (evp, 24 * ncols c i)).part
    (by simp only; omega) (by decide)
  let y := ProverAsm.Mle.F192.ofE (valOf c d i j)
  let vs2 : List (BitVec 64) := [off evp (24 * j), BitVec.ofNat 64 (16 * j), BitVec.ofNat 64 i, 0, 0, 0, evp, BitVec.ofNat 64 (ncols c i), BitVec.ofNat 64 j, 0, 0, BitVec.ofNat 64 (24 * j), y.c0, y.c1, y.c2]
  have hrs2 : backT.regions (gh c vs2) = frameReg c.m0 :: [(off evp (24 * j), 24)] := rfl
  have pin : ∀ q, InRange (off evp (24 * j)) 24 q → InRange evp (24 * ncols c i) q := fun q hq ↦ by
    have e : (off evp (24 * j)).toNat = evp.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hq
    exact (inRange_iff (by omega)).mpr (by omega)
  have hnd := own_nodup k2
  have f2p := fun (o : Nat) ↦ frame_ptr (k := k) (st := st2) H hrs2 o
  -- What both leaves have.
  have key : ∀ (lf : Leaf) (st3 : MachineState), lf.Holds (backT.envAt k (gh c vs2) st2.data) k st3 → lf.S = wBack.S0 → KeptC c (depth c.m0) σ2 lines (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1) (clr (itOf c) st3.data) →
      (st3.data.dmem.get? (itOf c)).isSome → Stay c [] (P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) (clr (itOf c) st2.data) (clr (itOf c) st3.data) →
      (∀ q, InRange evp (24 * ncols c i) q → ¬ InRange (off evp (24 * j)) 24 q → (clr (itOf c) st3.data).dmem.get? q = (clr (itOf c) st2.data).dmem.get? q) →
      Ser c i (j + 1) σ2 lines P d res cb evp sp bytes pv st3.data := by
    intro lf st3 hl3 hS3 k3 i3 s3 hev3
    have rg3 := fun {q v} (hx : wBack.S0.reg q = some v) ↦ tmpl_reg hl3 (hS3 ▸ hx)
    have hM3 := hM2.stay he H s3 k3 fun _ hb ↦ hb
    have s := (s12.sub (bs' := P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) fun _ hb ↦ mid_blocks hb).trans s3 fun _ h ↦ h
    have inc : ∀ n, BinOp.add.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 (n * j)) = BitVec.ofNat 64 (n * (j + 1)) := fun n ↦ by rw [add64, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
    refine ⟨⟨hM3, i3, s.word (os := [480]) (by decide) (by decide) h.busy.tables⟩, rg3 (v := .var 21) (by decide +kernel), (rg3 (v := .ptr 0 1544) (by decide +kernel)).trans (f2p 1536),
      (rg3 (v := .bin .add .W64 (.var 27) (.lit 1)) (by decide +kernel)).trans ?_, (rg3 (v := .bin .add .W64 (.lit 16) (.var 20)) (by decide +kernel)).trans (inc 16),
      (rg3 (v := .bin .add .W64 (.lit 24) (.var 30)) (by decide +kernel)).trans (inc 24), s.word (os := [384]) (by decide) (by decide) h.head, s.word (os := [192]) (by decide) (by decide) h.size, fun t ht ↦ ?_⟩
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = _
      rw [add64, ← BitVec.ofNat_add]
    rcases Nat.lt_or_ge t j with hlt | hge
    · -- A value stored before.
      have e : (off evp (24 * t)).toNat = evp.toNat + 24 * t := toNat_add_ofNat _ _ (by omega)
      have e' : (off evp (24 * j)).toNat = evp.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
      intro o ho
      have ho' : o < 24 := ho
      have hq : InRange (off evp (24 * t)) 24 (off evp (24 * t) + BitVec.ofNat 64 o) := inRange_lt' ho'
      have hq' := (inRange_iff (by rw [e]; omega)).mp hq
      have hin : InRange evp (24 * ncols c i) (off evp (24 * t) + BitVec.ofNat 64 o) := (inRange_iff (by omega)).mpr (by omega)
      rw [hev3 _ hin fun hx ↦ by have := (inRange_iff (by rw [e']; omega)).mp hx; omega, s12.blocks _ hevo _ hin]
      exact h.vals t hlt o ho
    · obtain rfl : t = j := by omega
      have hreg1 : (backT.regions (gh c vs2))[1]? = some (off evp (24 * t), 24) := rfl
      have y0 := leaf_word hl3.1 (show hasWord backT lf.S 1 0 (.var 31) = true by rw [hS3]; decide +kernel) hreg1
      have y1 := leaf_word hl3.1 (show hasWord backT lf.S 1 8 (.var 32) = true by rw [hS3]; decide +kernel) hreg1
      have y2 := leaf_word hl3.1 (show hasWord backT lf.S 1 16 (.var 33) = true by rw [hS3]; decide +kernel) hreg1
      have hb := ProverX64V3Clmul.Mle.MleEval.bytes_of_eAt place.noWrap (show ProverX64V3Clmul.Mle.EqEval.EAt st3.data.dmem (off evp (24 * t)) (valOf c d i t) from ⟨by have := y0; rwa [z0] at this, y1, y2⟩)
      exact fun o ho ↦ (clr_off fun e ↦ k2.own_task H hevo (by have := pin _ (inRange_lt' (a := off evp (24 * t)) (n := 24) (show o < 24 from ho)); rwa [e] at this)).trans (hb o ho)
  have rest : ∀ st3 : MachineState, (∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (off evp (24 * j)) 24 q → (clr (itOf c) st3.data).dmem.get? q = (clr (itOf c) st2.data).dmem.get? q) →
      ∀ q, InRange evp (24 * ncols c i) q → ¬ InRange (off evp (24 * j)) 24 q → (clr (itOf c) st3.data).dmem.get? q = (clr (itOf c) st2.data).dmem.get? q := fun _ h q hq hn ↦ h q (k2.own_stk H hevo hq) hn
  refine busy_walk_own 2 (1, 24) (V := InRange (off evp (24 * j)) 24) (bs := P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1)
    (fun b hb ↦ let ⟨h1, h2⟩ := keep_blocks hnd rfl hb; ⟨h1, fun q hq hx ↦ h2 (own_eq k2 h1 hevo hq (pin q hx))⟩) H k2 i2 hbp2 hp wBack hrs2 ⟨place, trivial⟩ ⟨trivial, trivial⟩ (fun r hr ↦ by rw [hrs2] at hr; cases hr)
    (fun r hr ↦ by obtain rfl := Option.some.inj (hr.symm.trans (by rw [hrs2]; rfl)); exact ⟨Nat.le_refl 24, fun _ h ↦ h⟩) (fun q hq ↦ ⟨_, hevo, pin q hq⟩) hpc2' rfl
    ⟨(sv .r13 rfl).trans (rg (v := .var 21) (by decide +kernel)), (sv .rbx rfl).trans (rg (v := .var 25) (by decide +kernel)), (sv .r14 rfl).trans (rg (v := .var 27) (by decide +kernel)),
      (sv .r15 rfl).trans (rg (v := .var 20) (by decide +kernel)), (sv .r12 rfl).trans (rg (v := .var 30) (by decide +kernel)), trivial⟩
    ⟨frame_in H hrs2 (.ofNat (w2 (by decide) hM2.len)), frame_in H hrs2 (.of (w2 (by decide) hw384) (congrArg BitVec.toNat (f2p 1536))), frame_in H hrs2 (.of x0 rfl),
      frame_in H hrs2 (by have := ByteWord.of (v := y.c1) x1 rfl; rwa [show gf c.m0 1152 + 8#64 = gf c.m0 1160 from (gf_add c.m0 1152 8).symm] at this),
      frame_in H hrs2 (by have := ByteWord.of (v := y.c2) x2 rfl; rwa [show gf c.m0 1152 + 16#64 = gf c.m0 1168 from (gf_add c.m0 1152 16).symm] at this), trivial⟩
    trivial ⟨?_, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial⟩ (q1.trans q2)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 q3 k3 i3 s3 v3 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 q3 k3 i3 s3 v3 ↦ ?_⟩, trivial⟩
  · show BinOp.add.apply .W64 evp (BitVec.ofNat 64 (24 * j)) = off evp (24 * j) + BitVec.ofInt 64 0
    rw [add64, add_ofInt_zero]
  · have e := hl3.2.1.1
    change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (ncols c i)) (BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1))) = true at e
    rw [add64, ← BitVec.ofNat_add, eq64, Bool.not_eq_true', decide_eq_false_iff_not] at e
    exact cont st3 σ2 q3 (key _ st3 hl3 rfl k3 i3 s3 (rest st3 v3)) (.inl ⟨hl3.2.2, Nat.lt_of_le_of_ne hj fun hx ↦ e (by rw [← hx])⟩)
  · have e := hl3.2.1.1
    change (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (ncols c i)) (BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1))) = false at e
    rw [add64, ← BitVec.ofNat_add, eq64, Bool.not_eq_false', decide_eq_true_eq] at e
    have := congrArg BitVec.toNat e
    rw [ofNat_word (by omega), ofNat_word (by omega)] at this
    exact cont st3 σ2 q3 (key _ st3 hl3 rfl k3 i3 s3 (rest st3 v3)) (.inr ⟨hl3.2.2, this.symm⟩)

/-- **The loop.** -/
theorem loop (he : Entry c) (hp : Placed tableCode k) (hmle : MleTaskSpec c.rt Sm) (hS : Sm + 3840 + 112 ≤ c.S) {s0 : MachineState} {R : MachineState → Prop}
    (stop : ∀ st', TableRefused k s0 st' → R st') (cont : ∀ st' σ'', Reaches s0 st' → Ser c i (ncols c i) σ'' lines P d res cb evp sp bytes pv st'.data → st'.pc = Host.addrOf (k + 5298) → Eventually (step1 Host.exe) R st') :
    ∀ n j σ' (st : MachineState), ncols c i - j = n → j < ncols c i → st.pc = Host.addrOf (k + 5274) → Ser c i j σ' lines P d res cb evp sp bytes pv st.data → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, j, _, _, hn, hj, _, _, _ => absurd hj (by omega)
  | n + 1, j, σ', st, hn, hj, hpc, h, hr => turn he hp hmle hS hj hpc h hr stop fun st' σ'' hr' h' hx ↦ by
    rcases hx with ⟨hpc', hlt⟩ | ⟨hpc', e⟩
    · exact loop he hp hmle hS stop cont n (j + 1) σ'' st' (by omega) hlt hpc' h' hr'
    · rw [e] at h'
      exact cont st' σ'' hr' h' hpc'

/-- **The thread computes the values itself**, 5264 to the cut, or an allocation of `mle_eval` was refused. -/
public theorem serial (he : Entry c) (hp : Placed tableCode k) (hmle : MleTaskSpec c.rt Sm) (hS : Sm + 3840 + 112 ≤ c.S) :
    Stretch k 5264 (fun m ↦ Busy c i σ' lines P d res cb evp sp bytes pv m ∧ Regs c i P evp m) (At k 5302 fun m ↦ ∃ σ'', EvalsCut c i σ'' lines P d res cb (evp, ncols c i) sp bytes pv m) := by
  rintro m ⟨h, g⟩
  have H : HomeC c := he.home (by omega)
  have kc := h.mid.keptC H
  have hbp : reg m .rbp = rspOf c.m0 - 8#64 := h.mid.finals.body.rbp
  obtain ⟨n0, n1, -, -⟩ := Entry.inp_sizes he h.mid.lt
  let X : BitVec 64 := BitVec.ofNat 64 (ncols c i)
  have hrs : serT.regions (gh c [0, 0, BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n, BitVec.ofNat 64 (24 * ncols c i), 0, X]) = frameReg c.m0 :: [] := rfl
  have fp := fun (o : Nat) ↦ frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 5264)⟩) H hrs o
  refine busy_walk 1 (st := ⟨m, _⟩) H kc h.some hbp hp wSer hrs trivial trivial (fun r hr ↦ by rw [hrs] at hr; cases hr) rfl rfl ⟨g.r13, g.r15, g.rbx, g.r12, trivial⟩
    ⟨frame_in H hrs (.ofNat ((frame_busy H (by decide)).mp h.mid.len)), frame_in H hrs (.of ((frame_busy H (by decide)).mp h.mid.env.1) (congrArg BitVec.toNat (fp 1536))), trivial⟩ trivial trivial (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(192, 200), (384, 392)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ ?_⟩, ⟨8, [(192, 200), (384, 392)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 i1 s1 ↦ ?_⟩, trivial⟩
  · have e := hl.2.1.1
    change CmpOp.eq.apply .W64 X (BitVec.ofNat 64 0) = true at e
    rw [eq64, decide_eq_true_eq] at e
    have := congrArg BitVec.toNat e
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ ncols c i = 0; omega)
  have rg := fun {q v} (hx : wSer.S1.reg q = some v) ↦ tmpl_reg hl hx
  have tw := fun {o v} (hx : hasWord serT wSer.S1 0 (o + 8) v = true) ↦ tmpl_word H hrs hl (o := o) (v := v) hx
  have hM := h.mid.stay he H s1 k1 fun _ hb ↦ mid_blocks hb
  have w192 : FW c st1.data 192 (24 * ncols c i) := by
    have := tw (o := 192) (v := .var 24) (by decide +kernel)
    have e : ((Sym.var 24).eval (serT.envAt k (gh c [0, 0, BitVec.ofNat 64 i, P.tables, BitVec.ofNat 64 c.a.n, BitVec.ofNat 64 (24 * ncols c i), 0, X]) m)).toNat = 24 * ncols c i := ofNat_word (n := 24 * ncols c i) (by omega)
    exact e ▸ this
  refine loop he hp hmle hS (fun _ h ↦ .inr h) (fun st2 σ2 r2 h2 hpc2 ↦ ?_) _ 0 σ' st1 rfl n0 hl.2.2 ⟨⟨hM, i1, s1.word (os := [480]) (by decide) (by decide) h.tables⟩, rg (v := .var 21) (by decide +kernel),
    (rg (v := .ptr 0 1544) (by decide +kernel)).trans (fp 1536), rg (v := .lit 0) (by decide +kernel), rg (v := .lit 0) (by decide +kernel), rg (v := .lit 0) (by decide +kernel),
    (frame_busy H (by decide)).mpr (congrArg BitVec.toNat (fp 1536) ▸ (tw (o := 384) (v := .ptr 0 1544) (by decide +kernel) : FW c st1.data 384 ((Sym.ptr 0 ((1536 + 8 : Nat) : Int)).eval _).toNat)), (frame_busy H (by decide)).mpr w192, fun t ht ↦ absurd ht (Nat.not_lt_zero t)⟩ r1
  -- The loop is over.
  have hb := h2.busy
  have k2 := hb.mid.keptC H
  have hbp2 : reg st2.data .rbp = rspOf c.m0 - 8#64 := hb.mid.finals.body.rbp
  have w := fun {o v : Nat} (ho : o < 3833) (hw : FW c (clr (itOf c) st2.data) o v) ↦ (frame_busy H ho).mp hw
  have hrs2 : serEndT.regions (gh c [itOf c, 0, BitVec.ofNat 64 i, 0, 0, BitVec.ofNat 64 (24 * ncols c i), evp]) = frameReg c.m0 :: [(itOf c, 1)] := rfl
  refine busy_walk 1 H k2 hb.some hbp2 hp wSerEnd hrs2 ⟨task_seen H hb.some, trivial⟩ ⟨trivial, trivial⟩ (fun r hr ↦ (Option.some.inj (hr.symm.trans (by rw [hrs2]; rfl)))) hpc2 rfl ⟨h2.r13, trivial⟩
    ⟨frame_in H hrs2 (.of (w (by decide) hb.mid.words.inTask) ?_), frame_in H hrs2 (.of (w (by decide) hb.mid.buf.1) rfl), frame_in H hrs2 (.ofNat (w (by decide) h2.size)), trivial⟩ trivial trivial (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) ⟨trivial, trivial⟩ r2 ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 i3 s3 ↦ .done _ (.inl ⟨hl3.2.2, σ2, ?_⟩)⟩, trivial⟩
  · show (itOf c + BitVec.ofInt 64 0).toNat = _
    rw [add_ofInt_zero]
  have hz := busy_zero hl3 (j := 1) (by rw [hrs2]; rfl) (by decide +kernel)
  have ceq : ∀ q, st3.data.dmem.get? q = (clr (itOf c) st3.data).dmem.get? q := fun q ↦ by
    by_cases e : q = itOf c
    · rw [e, clr_self, hz]
    · rw [clr_off e]
  have s4 : Stay c [] (P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1) (clr (itOf c) st3.data) st3.data := stay_eq rfl ceq
  have s := s3.trans s4 fun _ h ↦ h
  have hevo : (evp, 24 * ncols c i) ∈ P.blocks c.a.n ++ evalBlocks res cb (evp, ncols c i) ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hel : (evalsAt d i).length = ncols c i := by rw [Entry.evals_eq he hb.mid.lt hb.mid.run, List.length_map]
  have hv : Statement.Bus.EsAt (clr (itOf c) st2.data).dmem evp (evalsAt d i) := es_each (by rw [hel]; exact (own_live k2 hevo).2.1) fun t ht ↦ by
    have := h2.vals t (hel ▸ ht)
    have e : (evalsAt d i)[t] = valOf c d i t := by
      simp only [Entry.evals_eq he hb.mid.lt hb.mid.run, List.getElem_map]
      exact congrArg (mleValue · _) (List.getElem_eq_getD _)
    rwa [e]
  exact (hb.mid.stay he H s (k3.unset H (by omega) hz) fun _ hb ↦ mid_blocks hb).cut he (tmpl_reg hl3 (v := .var 21) (by decide +kernel)) (tmpl_reg hl3 (v := .var 25) (by decide +kernel)) (tmpl_reg hl3 (v := .var 24) (by decide +kernel))
    (s.word (os := [480]) (by decide) (by decide) hb.tables) (es_keep hv ((s.blocks.same hevo le_rfl).head (by rw [hel])))

end

#guard_axioms serial

end ProverAsm.Bus.X64.Table.Prove.Evals
