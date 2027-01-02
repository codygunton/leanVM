module

public import ProverAsm.Bus.X64.Table.Prove.ClaimKeep
public import ProverAsm.Bus.X64.Table.Prove.DropVec
public import ProverAsm.Contract.Bus.Rows.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.BodyKit.Leave
import ProverAsm.Bus.X64.Table.Prove.Done.Walks
import all ProverAsm.Bus.X64.Table.Prove.Done.Walks
import ProverAsm.Runtime.Fragment
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The end of `table_sumcheck::prove` (5523 to the return)

`done`: from the six claims to the return. The code writes the result's `Vec`, frees the point, the weights and the tables, and returns. `Ended` is what the caller gets: the blocks of the claims and of the
proof, the result, the claims, the transcript. No allocation is made, so there is no other end.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Done

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode Back)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

set_option Elab.async false

/-- The result's `Vec`: its capacity, its address and its length. -/
@[expose] public def OutAt (c : TCall) (res : BitVec 64) (d : DataMem) : Prop :=
  WordAt d (reg c.m0 .rdi) 8 6 ∧ WordAt d (reg c.m0 .rdi + BitVec.ofNat 64 8) 8 res.toNat ∧ WordAt d (reg c.m0 .rdi + BitVec.ofNat 64 16) 8 6

/-- The blocks that the caller gets. -/
public abbrev outBlocks (res : BitVec 64) (cb : List ClaimBufs) (pv : VecHdr) : List (BitVec 64 × Nat) := claimBlocks res cb ++ pv.block 1

/-- **The call returned.** -/
public structure Ended [Host] (c : TCall) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (σ' : RtState) (st : MachineState) : Prop where
  back : Back c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (c.a.written c.m0) c.m0 σ' (outBlocks res cb pv) st
  transcript : TranscriptIn σ' st.data.dmem (reg c.m0 .r8) c.a.ps sp bytes pv
  out : OutAt c res st.data.dmem
  claims : ClaimsTo st.data.dmem res d cb

/-- What stays to the end. -/
structure Kp [Host] (c : TCall) (lines : Nat → BitVec 64 × Nat) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (σ' : RtState)
    (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  rbp : reg m .rbp = rspOf c.m0 - 8#64
  kept : KeptC c (depth c.m0) σ' lines own m
  transcript : TranscriptIn σ' m.dmem (reg c.m0 .r8) c.a.ps sp bytes pv
  out : OutAt c res m.dmem
  claims : ClaimsTo m.dmem res d cb

theorem num_zero {x : Nat} (h : x < 2 ^ 64) : CmpOp.eq.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 0) = decide (x = 0) := by
  rw [eq64, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact ⟨fun hx ↦ by rw [← ofNat_word h, hx]; rfl, fun hx ↦ hx ▸ rfl⟩

theorem word_lt {d : DataMem} {a : BitVec 64} {x : Nat} (h : WordAt d a 8 x) : x < 2 ^ 64 := Nat.lt_of_lt_of_le (h.2 ▸ wordOf_lt_pow d a 8) (by decide)

theorem out_keep {c : TCall} {res : BitVec 64} {d d' : DataMem} (h : OutAt c res d) (hs : Same d d' (reg c.m0 .rdi) 24) : OutAt c res d' :=
  ⟨word_same h.1 (hs.head (by decide)), word_same h.2.1 (hs.part 8 8 (by decide)), word_same h.2.2 (hs.part 16 8 (by decide))⟩

theorem claims_same {d d' : DataMem} {res : BitVec 64} {dr : Driver} {cb : List ClaimBufs} (h : ClaimsTo d res dr cb) (h6 : cb.length = 6) (hs : ∀ b ∈ claimBlocks res cb, Same d d' b.1 b.2) : ClaimsTo d' res dr cb :=
  claims_keep h (fun j hj ↦ (hs _ (.head _)).part (claimsBytes * j) claimsBytes (by have : claimsBytes = 48 := rfl; have : claimsBytes * j = 48 * j := rfl; simp only; omega)) fun b hb ↦ hs b (.tail _ hb)

section
variable [Host] {c : TCall} {k Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {own : List (BitVec 64 × Nat)} {s0 st : MachineState} {rows : Nat → Nat} {ts : List Table}

theorem Kp.stay {own' : List (BitVec 64 × Nat)} {m m' : MachineData} {σ'' : RtState} {L : List (Nat × Nat)} (he : Entry c) (H : HomeC c) (h : Kp c lines d res cb sp bytes pv σ' own m) (h6 : cb.length = 6)
    (s : Stay c L own' m m') (hk : KeptC c (depth c.m0) σ'' lines own' m') (hb : ∀ b ∈ outBlocks res cb pv, b ∈ own') : Kp c lines d res cb sp bytes pv σ'' own' m' :=
  ⟨s.rbp.trans h.rbp, hk, s.transcript he H h.transcript hk fun b hx ↦ ⟨hb b (List.mem_append_right _ hx), hb b (List.mem_append_right _ hx)⟩,
    out_keep h.out fun _ hi ↦ s.own _ ⟨_, .head _, inRange_lt' hi⟩, claims_same h.claims h6 fun b hx ↦ s.blocks.same (hb b (List.mem_append_left _ hx)) le_rfl⟩

/-- The got slot of `free` as a template's word. -/
theorem free_slot {f : Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} (hk : KeptC c f σ' lines own m) : ByteWord m.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "free").toBitVec := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact got_label hk (by decide +kernel)

/-- **The tables are dropped, and the function returns** (from 5539). -/
theorem last (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (hdrop : TableVecDropSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) (K : Kp c lines d res cb sp bytes pv σ' own st.data) (h6 : cb.length = 6)
    (ht6 : ts.length = 6) (hT : TablesAt st.data.dmem P.tables c.a P.bufs rows ts) (hw : FW c st.data 1344 6 ∧ FW c st.data 1352 P.tables.toNat ∧ FW c st.data 1360 6)
    (hperm : own.Perm (P.tabs ++ outBlocks res cb pv)) (hpc : st.pc = Host.addrOf (k + 5539)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ σ'', Ended c d res cb sp bytes pv σ'' st) st := by
  refine table_walk (vs := []) H K.kept K.rbp hp wDrop (rs := []) rfl trivial trivial hpc rfl trivial trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨rfl, trivial⟩ hr
    ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  have mt : ∀ b ∈ P.tabs, b ∈ own := fun b hb ↦ hperm.mem_iff.mpr (List.mem_append_left _ hb)
  have mo : ∀ b ∈ outBlocks res cb pv, b ∈ own := fun b hb ↦ hperm.mem_iff.mpr (List.mem_append_right _ hb)
  have hdi : reg st1.data .rdi = tf c.m0 1344 := (tmpl_reg hl1 (show wDrop.S0.reg .rdi = some (.ptr 0 1352) by decide +kernel)).trans (frame_ptr (rs := []) H rfl 1344)
  refine drop_rest (rest := outBlocks res cb pv) H hdrop hSr k1 ht6 (tables_stay hT ht6.le s1 mt)
    ⟨s1.word (os := [1344]) (by decide) (by decide) hw.1, s1.word (os := [1352]) (by decide) (by decide) hw.2.1, s1.word (os := [1360]) (by decide) (by decide) hw.2.2⟩ hperm hl1.2.2.1 hdi r1 fun st2 σ2 k2 s2 p2 r2 ↦ ?_
  have K2 := K.stay he H h6 (s1.trans s2 mo) k2 fun _ hb ↦ hb
  refine leave H hp wRet (by decide +kernel) K2.kept K2.rbp (p2.trans hl1.2.2.2) r2 fun st3 hb hs ↦ .done _ ⟨σ2, hb, ?_, out_keep K2.out fun _ _ ↦ hs _, claims_same K2.claims h6 fun _ _ _ _ ↦ hs _⟩
  exact K2.transcript.keep (fun q _ ↦ hs q) (ProverAsm.Transcript.X64Tier.ProverStateAt.live K2.transcript.2)

/-- **The weights are freed** (from 5533). -/
theorem weights (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hdrop : TableVecDropSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S)
    (K : Kp c lines d res cb sp bytes pv σ' own st.data) (h6 : cb.length = 6) (ht6 : ts.length = 6) (hT : TablesAt st.data.dmem P.tables c.a P.bufs rows ts)
    (hw : FW c st.data 1344 6 ∧ FW c st.data 1352 P.tables.toNat ∧ FW c st.data 1360 6) (hq : FW c st.data 1280 P.eqr.2 ∧ FW c st.data 1288 P.eqr.1.toNat)
    (hperm : own.Perm ([(P.eqr.1, 24 * P.eqr.2)].filter (fun r ↦ 0 < r.2) ++ (P.tabs ++ outBlocks res cb pv))) (hpc : st.pc = Host.addrOf (k + 5533)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ σ'', Ended c d res cb sp bytes pv σ'' st) st := by
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hlt := word_lt hq.1
  have hrs : eqrT.regions (gh c [gotAddr "free", BitVec.ofNat 64 P.eqr.2, P.eqr.1]) = frameReg c.m0 :: [(gotAddr "free", 8)] := rfl
  have mr : ∀ b ∈ P.tabs ++ outBlocks res cb pv, b ∈ own := fun b hb ↦ hperm.mem_iff.mpr (List.mem_append_right _ hb)
  refine table_walk H K.kept K.rbp hp wEqr hrs ⟨got_seen H K.kept hsy, trivial⟩ ⟨trivial, trivial⟩ hpc rfl trivial ⟨frame_in H hrs (.ofNat hq.1), frame_in H hrs (.of hq.2 rfl), free_slot K.kept, trivial⟩
    ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, rfl, trivial⟩ hr
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · have hx := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 P.eqr.2) (BitVec.ofNat 64 0) = true at hx
    rw [num_zero hlt] at hx
    have h0 := of_decide_eq_true hx
    refine last he H hp hdrop hSr (K.stay he H h6 s1 k1 fun b hb ↦ mr b (List.mem_append_right _ hb)) h6 ht6 (tables_stay hT ht6.le s1 fun b hb ↦ mr b (List.mem_append_left _ hb))
      ⟨s1.word (os := [1344]) (by decide) (by decide) hw.1, s1.word (os := [1352]) (by decide) (by decide) hw.2.1, s1.word (os := [1360]) (by decide) (by decide) hw.2.2⟩ ?_ hl1.2.2 r1
    rw [h0] at hperm
    exact hperm
  · have hx := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 P.eqr.2) (BitVec.ofNat 64 0) = false at hx
    rw [num_zero hlt] at hx
    have h0 := of_decide_eq_false hx
    have hperm' : own.Perm ((P.eqr.1, 24 * P.eqr.2) :: (P.tabs ++ outBlocks res cb pv)) := by
      rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)] at hperm
      exact hperm
    refine free_rest H hfree hSr k1 hperm' hl1.2.2.1 (tmpl_reg hl1 (show wEqr.S1.reg .rdi = some (.var 21) by decide +kernel)) r1 fun st2 σ2 k2 s2 p2 r2 ↦ ?_
    have s := s1.trans s2 mr
    exact last he H hp hdrop hSr (K.stay he H h6 s k2 fun b hb ↦ List.mem_append_right _ hb) h6 ht6 (tables_stay hT ht6.le s fun b hb ↦ List.mem_append_left _ hb)
      ⟨s.word (os := [1344]) (by decide) (by decide) hw.1, s.word (os := [1352]) (by decide) (by decide) hw.2.1, s.word (os := [1360]) (by decide) (by decide) hw.2.2⟩ (.refl _) (p2.trans hl1.2.2.2) r2

/-- The leaves of the walk that writes the result. -/
def OutOk (S : SState) : Bool :=
  decide (S.reg .rbp = some (.var 18)) && writesWithin S [(1, 0, 24), (0, 0, 8)] && hasWord doneT S 1 0 (.lit 6) && hasWord doneT S 1 8 (.var 21) && hasWord doneT S 1 16 (.lit 6)

omit [Host] in
theorem outOk0 : OutOk wDone.S0 = true := by decide +kernel
omit [Host] in
theorem outOk1 : OutOk wDone.S1 = true := by decide +kernel

omit [Host] in
theorem blocks_split (P : Ptrs) (n : Nat) : P.blocks n = P.tabs ++ ([(P.eqr.1, 24 * P.eqr.2)].filter (fun r ↦ 0 < r.2) ++ [(P.chi, 24 * n)].filter fun r ↦ 0 < r.2) := by
  rw [← List.filter_append]; rfl

end

/-- **From the six claims to the return.** -/
public theorem done [Host] {c : TCall} {k Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {res : BitVec 64} {cb : List ClaimBufs} {sp : Sponge} {bytes : List UInt8}
    {pv : VecHdr} (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hdrop : TableVecDropSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 5523 (DoneCut c σ' lines P d res cb sp bytes pv) (fun st ↦ ∃ σ'', Ended c d res cb sp bytes pv σ'' st) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hF := h.finals
  have k0 := hF.body.keptC H
  obtain ⟨_, _, hdr⟩ := sentAt_driver h.run
  obtain ⟨h6, hl⟩ := he.sizes le_rfl hdr
  have hn := he.small
  refine (?_ : Eventually _ (fun st ↦ ∃ σ'', Ended c d res cb sp bytes pv σ'' st) _).mono fun _ hx ↦ .inl hx
  let st : MachineState := ⟨m, Host.addrOf (k + 5523)⟩
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hrw : (reg c.m0 .rdi, 24) ∈ ownWrites c := .head _
  let vs : List (BitVec 64) := [reg c.m0 .rdi, gotAddr "free", res, BitVec.ofNat 64 c.a.n, P.chi]
  let env := doneT.envAt k (gh c vs) st.data
  let rs : List (BitVec 64 × Nat) := [(reg c.m0 .rdi, 24), (gotAddr "free", 8)]
  have hrs : doneT.regions (gh c vs) = frameReg c.m0 :: rs := rfl
  have hsn : ∀ r ∈ rs, Seen c.S c.m0 m.dmem r := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact rw_seen H k0 hrw (by decide : 0 < 24)
    · obtain rfl := List.mem_singleton.mp hr
      exact got_seen H k0 hsy
  have hsep : SepRo doneT.ro 1 rs := ⟨⟨.inr (BodyKit.Apart.symm' (got_rw H k0 hsy hrw (by decide : 0 < 24))), trivial⟩, trivial, trivial⟩
  have hregs : AllOf (fun q : Reg64 × Sym ↦ reg m q.1 = q.2.eval env) doneT.regs := ⟨(k0.rsp.trans H.gf0.symm).trans (frame_ptr (k := k) (st := st) H hrs 0).symm, hF.body.rbp, h.r14, h.rcx, trivial⟩
  have hwords : AllOf (fun w : Write ↦ ByteWord m.dmem (env.base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval env)) doneT.words :=
    ⟨frame_in (k := k) (st := st) H hrs (.of hF.words0.out (congrArg BitVec.toNat (add_ofInt_zero _))), frame_in (k := k) (st := st) H hrs (.ofNat hF.words1.chi.2), frame_in (k := k) (st := st) H hrs (.of hF.words1.chi.1 rfl), free_slot k0, trivial⟩
  have hw24 : NoWrap (reg c.m0 .rdi) 24 := (H.regs _ (List.mem_append_left _ hrw)).1.1
  have hpw : ∀ r ∈ (ownWrites c).tail, Apart (reg c.m0 .rdi) 24 r.1 r.2 := by
    have hpw1 := (List.pairwise_append.mp he.regions.pw).1
    have hpw2 := (ownWrites_perm.pairwise_iff fun h ↦ BodyKit.Apart.symm' h).mpr (List.pairwise_append.mp (List.pairwise_append.mp hpw1).1).1
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw2).1).1
  -- What both leaves have.
  have key : ∀ (lf : Leaf) (st1 : MachineState) (o f' : Nat), lf.Holds env k st1 → OutOk lf.S = true → lf.S.reg .rsp = some (.ptr 0 (o : Nat)) → o + f' = depth c.m0 + 8 →
      KeptC c f' σ' lines (P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) st1.data ∧ reg st1.data .rbp = rspOf c.m0 - 8#64 ∧ FrSame c.m0 [(0, 0)] m.dmem st1.data.dmem ∧
        OwnSame (P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) m.dmem st1.data.dmem ∧ TranscriptIn σ' st1.data.dmem (reg c.m0 .r8) c.a.ps sp bytes pv ∧ OutAt c res st1.data.dmem := by
    intro lf st1 o f' hl1 hok ho hof
    simp only [OutOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨o2, o3⟩, w0⟩, w8⟩, w16⟩ := hok
    obtain ⟨k1, f1, q1⟩ := tmpl_leaf (st := st) (f' := f') (lim := [(1, 0, 24), (0, 0, 8)]) H k0 hrs hsn hsep hl1 ho hof o3 (fun q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hq
      · refine .inr ⟨by decide, fun b n hb ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (reg c.m0 .rdi, 24) = some (b, n) from hb))
        exact ⟨le_rfl, fun q hq ↦ .inl ⟨_, hrw, hq⟩⟩
      · obtain rfl := List.mem_singleton.mp hq
        exact .inl ⟨rfl, by decide⟩)
    have same : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ InRange (reg c.m0 .rdi) 24 q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq hx ↦ q1 q hq fun r hr h0 b n hb ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (reg c.m0 .rdi, 24) = some (b, n) from hb))
        exact fun hy ↦ hx ((inRange_iff hw24).mpr (by simpa using hy))
      · obtain rfl := List.mem_singleton.mp hr
        exact absurd rfl h0
    have sb : OwnSame (P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1) m.dmem st1.data.dmem := fun b hb q hq ↦ same q (k0.own_stk H hb hq) fun hx ↦ k0.own_rw H hb hq ⟨_, hrw, hx⟩
    refine ⟨k1, (tmpl_reg hl1 o2), f1, sb, ?_, ?_⟩
    · have hT : TranscriptIn σ' m.dmem (reg c.m0 .r8) c.a.ps sp bytes pv := ⟨hF.body.ground, hF.body.ps⟩
      refine hT.keep (fun q ⟨r, hr, hq⟩ ↦ ?_) (ProverAsm.Transcript.X64Tier.ProverStateAt.live hT.2)
      rcases ps_blocks (psIn c) hr with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exfalso
          rcases List.mem_cons.mp hr with e | hr
          · exact absurd (congrArg Prod.snd e) (show (24 : Nat) ≠ 288 by decide)
          · unfold TranscriptTier.PsHeap.blocks at hr
            rw [List.append_assoc] at hr
            rcases List.mem_append.mp hr with hr | hr
            · exact k0.own_rw H (List.mem_append_right _ hr) hq ⟨_, hrw, hq⟩
            · have hm : (reg c.m0 .rdi, 24) ∈ (ownWrites c).tail := .tail _ hr
              exact not_both_of_apart (hpw _ hm) hw24 hw24 hq hq
        · refine same q (fun hs ↦ H.stk_blocks hs (inl_reg ⟨r, .tail _ hx, hq⟩)) fun hy ↦ ?_
          exact not_both_of_apart (hpw r hx) hw24 (H.regs r (List.mem_append_left _ (.tail _ hx))).1.1 hy hq
      · exact sb r (List.mem_append_right _ hx) q hq
    · have hreg1 : (doneT.regions (gh c vs))[1]? = some (reg c.m0 .rdi, 24) := rfl
      have u0 := leaf_word hl1.1 w0 hreg1
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at u0
      exact ⟨u0, leaf_word hl1.1 w8 hreg1, leaf_word hl1.1 w16 hreg1⟩
  have hw := hF.words1
  have fw := fun {d' : DataMem} (f : FrSame c.m0 [(0, 0)] m.dmem d') {o v : Nat} (ho : o ∈ [1344, 1352, 1360, 1280, 1288]) (hx : WordAt m.dmem (gf c.m0 o) 8 v) ↦
    f.word (clearAll_at (L := [(0, 0)]) (os := [1344, 1352, 1360, 1280, 1288]) (by decide) ho).1 (clearAll_at (L := [(0, 0)]) (os := [1344, 1352, 1360, 1280, 1288]) (by decide) ho).2 hx
  have mt : ∀ b ∈ P.tabs, b ∈ P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1 := fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
  let Q := [(P.eqr.1, 24 * P.eqr.2)].filter fun r : BitVec 64 × Nat ↦ 0 < r.2
  have hsplit : P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1 = (P.tabs ++ Q) ++ ([(P.chi, 24 * c.a.n)].filter (fun r ↦ 0 < r.2) ++ outBlocks res cb pv) := by
    rw [blocks_split]; simp only [Q, outBlocks, List.append_assoc]
  have hswap : ∀ Z : List (BitVec 64 × Nat), ((P.tabs ++ Q) ++ Z).Perm (Q ++ (P.tabs ++ Z)) := fun Z ↦ by
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right Z
  refine tmpl_walk (st := st) H k0 hp wDone hrs hsn hsep rfl (fun _ hm ↦ mem_of_allOf hregs hm) (fun _ hm ↦ mem_of_allOf hwords hm) (fun q hq ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨trivial, rfl, trivial⟩ (Reaches.refl _) ⟨fun st1 hl1 r1 ↦ ?_, fun st1 hl1 r1 ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hq]; rfl
  · obtain ⟨k1, b1, f1, o1, t1, u1⟩ := key _ _ 8 (depth c.m0) hl1 outOk0 (by decide +kernel) (by omega)
    have hx := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 c.a.n) (BitVec.ofNat 64 0) = true at hx
    rw [num_zero (by omega)] at hx
    have h0 := of_decide_eq_true hx
    refine weights he H hp hfree hdrop hSr ⟨b1, k1, t1, u1, claims_same h.claims h.count fun b hb ↦ o1.same (List.mem_append_left _ (List.mem_append_right _ hb)) le_rfl⟩ h.count h6
      (hF.tables.keep h6.le fun b hb ↦ o1.same (mt b hb) le_rfl) ⟨fw f1 (by decide) hw.tables.1, fw f1 (by decide) hw.tables.2.1, fw f1 (by decide) hw.tables.2.2⟩
      ⟨fw f1 (by decide) hw.eqr.1, fw f1 (by decide) hw.eqr.2⟩ ?_ hl1.2.2 r1
    rw [hsplit, h0]
    exact hswap _
  · obtain ⟨k1, b1, f1, o1, t1, u1⟩ := key _ _ 0 (depth c.m0 + 8) hl1 outOk1 (by decide +kernel) (by omega)
    have hx := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 c.a.n) (BitVec.ofNat 64 0) = false at hx
    rw [num_zero (by omega)] at hx
    have h0 := of_decide_eq_false hx
    have hperm : (P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1).Perm ((P.chi, 24 * c.a.n) :: ((P.tabs ++ Q) ++ outBlocks res cb pv)) := by
      rw [hsplit, List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)]
      exact List.perm_middle
    have mr : ∀ b ∈ (P.tabs ++ Q) ++ outBlocks res cb pv, b ∈ P.blocks c.a.n ++ claimBlocks res cb ++ pv.block 1 := fun b hb ↦ hperm.mem_iff.mpr (.tail _ hb)
    refine free_rest H hfree hSr k1 hperm hl1.2.2.1 (tmpl_reg hl1 (show wDone.S1.reg .rdi = some (.var 23) by decide +kernel)) r1 fun st2 σ2 k2 s2 p2 r2 ↦ ?_
    have mo : ∀ b ∈ outBlocks res cb pv, b ∈ (P.tabs ++ Q) ++ outBlocks res cb pv := fun b hb ↦ List.mem_append_right _ hb
    have c2 : ClaimsTo st2.data.dmem res d cb := claims_same (claims_same h.claims h.count fun b hb ↦ o1.same (List.mem_append_left _ (List.mem_append_right _ hb)) le_rfl) h.count fun b hb ↦
      s2.blocks.same (mo b (List.mem_append_left _ hb)) le_rfl
    have sw := fun {o v : Nat} (ho : o ∈ [1344, 1352, 1360, 1280, 1288]) (hx : FW c st1.data o v) ↦ s2.word (os := [1344, 1352, 1360, 1280, 1288]) (by decide) ho hx
    refine weights he H hp hfree hdrop hSr
      ⟨s2.rbp.trans b1, k2, s2.transcript he H t1 k2 fun b hb ↦ ⟨mo b (List.mem_append_right _ hb), mo b (List.mem_append_right _ hb)⟩, out_keep u1 fun _ hi ↦ s2.own _ ⟨_, hrw, inRange_lt' hi⟩, c2⟩ h.count h6
      ((hF.tables.keep h6.le fun b hb ↦ o1.same (mt b hb) le_rfl).keep h6.le fun b hb ↦ s2.blocks.same (List.mem_append_left _ (List.mem_append_left _ hb)) le_rfl)
      ⟨sw (by decide) (fw f1 (by decide) hw.tables.1), sw (by decide) (fw f1 (by decide) hw.tables.2.1), sw (by decide) (fw f1 (by decide) hw.tables.2.2)⟩
      ⟨sw (by decide) (fw f1 (by decide) hw.eqr.1), sw (by decide) (fw f1 (by decide) hw.eqr.2)⟩ (hswap _) (p2.trans hl1.2.2.2) r2

#guard_axioms done

end ProverAsm.Bus.X64.Table.Prove.Done
