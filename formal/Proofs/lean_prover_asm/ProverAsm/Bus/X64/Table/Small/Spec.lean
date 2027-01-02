module

public import ProverAsm.Bus.X64.Table.Small.Value
public import ProverX64V3Clmul.Shim.Spec

/-!
# `table_sumcheck::message_small` meets its contract

`st_free`: the three frees and the return. `message_small_stop`: the contract with the stops at refused allocations alone (`AllocStop`), for a stack of `Sr + 1440` bytes, `Sr` the library's. `message_small`: the contract as its
callers take it, `MessageSmallSpec`.

No panic is reached: the summand's width is odd, so the groups' loop ends before its bounds checks fail, and `half ≤ 4`, `half ≤ |eqr|` keep the closures' indices in their rows.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb)
open ProverX64V3Clmul.Bus.TableSumcheckMessageSmall (code)

@[expose] public section

/-- **The return**, with the message. -/
structure Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (y : Dt) (σ : RtState) (st : MachineState) : Prop where
  run : Run rt S σ0 m0 Q σ [] st.data
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  regs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m0.regs.get64 r
  a : ∀ c < 3, WAt st.data.dmem Q (8 * c) (limb (msgA y) c)
  b : ∀ c < 3, WAt st.data.dmem Q (24 + 8 * c) (limb (msgB y) c)

/-- The result's two scalars. -/
def Res (Q : BitVec 64) (y : Dt) (d : DataMem) : Prop := (∀ c < 3, WAt d Q (8 * c) (limb (msgA y) c)) ∧ ∀ c < 3, WAt d Q (24 + 8 * c) (limb (msgB y) c)

end

public section

theorem Res.same {Q : BitVec 64} {y : Dt} {d d' : DataMem} (h : Res Q y d) (hd : ∀ a, InRange Q 48 a → d'.get? a = d.get? a) : Res Q y d' :=
  ⟨fun c hc ↦ (h.1 c hc).of_agree fun _ _ ↦ hd _ (ProverAsm.Runtime.inRange_add (by omega)), fun c hc ↦ (h.2 c hc).of_agree fun _ _ ↦ hd _ (ProverAsm.Runtime.inRange_add (by omega))⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {y : Dt} {k kf ka kb kc : Nat} {bs : List (BitVec 64 × Nat)} {ws : List (Nat × BitVec 64)} {st : MachineState}
  {R : MachineState → Prop} {q1 q2 q3 : BitVec 64}

omit [Host] in
theorem okS {L : List (Nat × Nat)} (h : offsOk L [1392, 1400, 1408, 1416, 1424, 1432] = true) : offsOk L ((svd m0).map (·.1)) = true := h

/-- A stretch that writes the frame alone leaves the result. -/
theorem res_did (E : Entry rt S σ0 m0 Q) (h : Run rt S σ0 m0 Q σ bs st.data) {d0 : DataMem} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {st' : MachineState}
    (D : Did (cx S σ0 m0 Q bs d0) pc ch L (fun _ ↦ False) st st') (hL : ∀ q ∈ L, q.2 ≤ 1448) {a : BitVec 64} (ha : InRange Q 48 a) : st'.data.dmem.get? a = st.data.dmem.get? a :=
  D.same a fun hn ↦ hn.elim id fun ⟨l, hl, h1, h2⟩ ↦ by
    have h1 : (rspOf m0).toNat - 1440 + l.1 ≤ _ := h1
    have h2 : _ < (rspOf m0).toNat - 1440 + l.2 := h2
    have h3 := hL l hl; have := E.fbN
    exact h.offStack E (.inl ha) (E.fScr (by omega) (by omega))

/-- **One free**, at the call: the result and the registers that the code still needs are kept. -/
theorem st_free1 (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) {q : BitVec 64} {n : Nat} (P : Pt rt S σ0 m0 Q σ ((q, n) :: bs) 0 (svd m0) st.data) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = q)
    (hr : Res Q y st.data.dmem) (cont : ∀ σ' st', Pt rt S σ0 m0 Q σ' bs 8 (svd m0) st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Res Q y st'.data.dmem → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have E := X.E
  refine free_run X.free E X.hSr P.run hpc (base_eq P.rsp) (q := q) (n := n) List.mem_cons_self hdi fun σ' st' c r ↦ ?_
  rw [List.erase_cons_head] at r
  refine cont σ' st' (P.call E X.hSr c r (fun a ha ↦ .inr ⟨_, List.mem_cons_self, ha⟩) (okS (by decide)) (fun _ h ↦ h)) c.pc c.regs (hr.same fun a ha ↦ ?_)
  have h1 := E.res a ha
  refine c.bytes a (P.run.kept a h1.1) (P.run.own h1.1) (fun hn ↦ h1.2 ?_) fun hn ↦ P.run.new a ⟨_, List.mem_cons_self, hn⟩ h1.1
  have h2 := (callee_scr E X.hSr P.rsp).1 hn
  have := E.rspB; have := E.fbN; have := X.hSr
  exact (ProverX64V3Clmul.KeccakGkr.scratchRet_iff E.rspB.1 E.rspB.2).2 (by omega)

/-- **The three frees and the return.** -/
theorem st_free (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (P : Pt rt S σ0 m0 Q σ (bs3 y q1 q2 q3) 8 (svd m0) st.data) (hpc : st.pc = Host.addrOf (k + 1017)) (hbp : reg st.data .rbp = q3) (h13 : reg st.data .r13 = q2)
    (h15 : reg st.data .r15 = q1) (h12 : reg st.data .r12 = BitVec.ofNat 64 y.w) (hr : Res Q y st.data.dmem) (cont : ∀ σ' st', Done rt S σ0 m0 Q y σ' st' → R st') : Eventually (step1 Host.exe) R st := by
  have E := X.E
  have h0 := X.w0
  refine P.to (sp' := 0) (ws' := svd m0) E X.hp hpc c1017 free_mem (by decide) (fun _ _ ↦ no_bad) (by simp) (by decide) (okS (by decide)) (fun _ h ↦ h) fun s1 env1 ev1 P1 D1 hs1 g1 _ ↦ ?_
  refine st_free1 X P1 hs1.1 ((g1 (.rdi, .reg .rbp) (by simp)).trans ((ev1.reg .rbp).trans hbp)) (hr.same fun a ha ↦ res_did E P.run D1 (by decide) ha) fun σ2 s2 P2 pc2 g2 r2 ↦ ?_
  have bx2 : reg s2.data .rbx = (Kraken.label! "free").toBitVec := (g2 .rbx rfl).trans (g1 (.rbx, .label "free") (by simp))
  have e13 : reg s2.data .r13 = q2 := (g2 .r13 rfl).trans ((D1.regs .r13 (by simp)).trans h13)
  have e15 : reg s2.data .r15 = q1 := (g2 .r15 rfl).trans ((D1.regs .r15 (by simp)).trans h15)
  have e12 : reg s2.data .r12 = BitVec.ofNat 64 y.w := (g2 .r12 rfl).trans ((D1.regs .r12 (by simp)).trans h12)
  refine P2.to (sp' := 0) (ws' := svd m0) E X.hp (pc2.trans hs1.2) c1021 free_mem (by decide) (fun _ _ ↦ no_bad) (by simp) (by decide) (okS (by decide)) (fun _ h ↦ h) fun s3 env3 ev3 P3 D3 hs3 g3 _ ↦ ?_
  have pc3 : s3.pc = Kraken.label! "free" := hs3.1.trans ((congrArg Int64.ofBitVec (show (Sym.reg Reg64.rbx).eval env3 = _ from (ev3.reg .rbx).trans bx2)).trans rfl)
  refine st_free1 X P3 pc3 ((g3 (.rdi, .reg .r13) (by simp)).trans ((ev3.reg .r13).trans e13)) (r2.same fun a ha ↦ res_did E P2.run D3 (by decide) ha) fun σ4 s4 P4 pc4 g4 r4 ↦ ?_
  have f15 : reg s4.data .r15 = q1 := (g4 .r15 rfl).trans ((D3.regs .r15 (by simp)).trans e15)
  have f12 : reg s4.data .r12 = BitVec.ofNat 64 y.w := (g4 .r12 rfl).trans ((D3.regs .r12 (by simp)).trans e12)
  refine P4.to (sp' := 0) (ws' := svd m0) E X.hp (pc4.trans hs3.2) c1023 free_mem (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (okS (by decide)) (fun _ h ↦ h) fun s5 env5 ev5 P5 D5 hs5 g5 _ ↦ ?_
  · rw [isZ_ev, show (Sym.reg Reg64.r12).eval env = _ from (ev.reg .r12).trans f12, ofNat_ne h0.1 h0.2]; rfl
  refine st_free1 X P5 hs5.1 ((g5 (.rdi, .reg .r15) (by simp)).trans ((ev5.reg .r15).trans f15)) (r4.same fun a ha ↦ res_did E P4.run D5 (by decide) ha) fun σ6 s6 P6 pc6 g6 r6 ↦ ?_
  refine P6.to (sp' := 1448) (ws' := []) E X.hp (pc6.trans hs5.2) c1027 free_mem (by decide) (fun _ _ ↦ no_bad) (by simp [outRg]) (by decide) rfl (fun _ h ↦ by cases h) fun s7 env7 ev7 P7 D7 hs7 g7 _ ↦ ?_
  have r7 := r6.same fun a ha ↦ res_did E P6.run D7 (by decide) ha
  have sv : ∀ r o, (r, Sym.load 0 o 8) ∈ outRg → o + 8 ≤ 1448 → (o, reg m0 r) ∈ svd m0 → s7.data.regs.get64 r = m0.regs.get64 r := fun r o h1 h2 h3 ↦ (g7 _ h1).trans ((ev7.load o h2).trans (P6.wds _ h3))
  refine .done _ (cont σ6 s7 ⟨P7.run, ?_, P7.rsp.trans ?_, fun r hr ↦ ?_, r7.1, r7.2⟩)
  · refine (show s7.pc = Int64.ofBitVec (env7.load 0 1440 8) from hs7).trans ?_
    rw [ev7.load 1440 (by decide)]
    have e : fB m0 + BitVec.ofNat 64 1440 = rspOf m0 := BitVec.sub_add_cancel _ _
    unfold fw retOf
    rw [e]
    refine congrArg Int64.ofBitVec (word_congr fun i hi ↦ ?_)
    have hB := E.fbN; have hR := E.rspB
    have e1 : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    have hsc : scratchRet m0 S (rspOf m0 + BitVec.ofNat 64 i) := E.fScr (by omega) (by omega)
    refine P6.run.same _ (E.stack hsc) (fun hs ↦ ?_) fun hq ↦ (E.res _ hq).2 hsc
    have := (ProverX64V3Clmul.KeccakGkr.scratch_iff hR.1).1 hs
    omega
  · show rspOf m0 - 1440#64 + 1448#64 = rspOf m0 + 8#64
    bv_omega
  · cases r <;> first
      | exact absurd hr (by decide)
      | exact sv .rbx 1392 (by simp [outRg]) (by omega) (by simp [svd])
      | exact sv .r12 1400 (by simp [outRg]) (by omega) (by simp [svd])
      | exact sv .r13 1408 (by simp [outRg]) (by omega) (by simp [svd])
      | exact sv .r14 1416 (by simp [outRg]) (by omega) (by simp [svd])
      | exact sv .r15 1424 (by simp [outRg]) (by omega) (by simp [svd])
      | exact sv .rbp 1432 (by simp [outRg]) (by omega) (by simp [svd])

/-- **The run of `message_small`.** -/
theorem st_run (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) : Eventually (step1 Host.exe) (fun st ↦ (∃ σ, Done rt S σ0 m0 Q y σ st) ∨ AllocStop st) ⟨m0, Host.addrOf (k + 0)⟩ :=
  st_blocks X (fun _ h ↦ .inr h) fun _ _ _ _ _ P pc a2 a3 bx h13 bp lo hi ↦ st_eq X P pc a2 a3 bx h13 bp lo hi fun _ M pc2 v ↦ st_msg X M pc2 v fun _ P3 pc3 bp3 h133 h153 h123 vA vB ↦
    st_free X P3 pc3 bp3 h133 h153 h123 ⟨vA, vB⟩ fun σ' _ h ↦ .inl ⟨σ', h⟩

/-- What the return says, as the contract says it. -/
theorem post_of {s : ProverAsm.Model.Table.Summand} {state : ProverAsm.Model.Table.State} {eqr : List LeanVM.Parameters.E} {half : Nat} {one : Bool} (hE : Entry rt S σ0 m0 (reg m0 .rdi)) (I : Inp S σ0 m0 (reg m0 .rdi) y)
    (v : Vals y s state eqr half one) (h : Done rt S σ0 m0 (reg m0 .rdi) y σ st) : MessageSmallPost rt S σ0 s state eqr half one m0 st.data := by
  have r := h.run
  have old : ∀ {a}, (m0.dmem.get? a).isSome → ¬ σ0.own a → Old σ0 m0 a := fun h1 h2 ↦ ⟨h1, h2⟩
  have own : NoGift σ0 σ m0 := r.rt.own
  refine ⟨σ, ⟨⟨h.regs, fun a hn hm ↦ r.kept a (old hm fun ho ↦ hn (.inl ho))⟩, r.rt.rtAt.1, r.rt.rtAt.2.1, fun a hn ↦ ?_, fun a ha ↦ (own a ha).imp_right .inl, r.rt.rtAt.2.2, r.rt.threads⟩, own, r.live, ?_, r.rt.hole, r.df⟩
  · have hm : (m0.dmem.get? a).isSome := by
      by_contra hc
      exact hn (.inr (.inr (.inr (by simpa using hc))))
    exact r.same a (old hm fun ho ↦ hn (.inl ho)) (fun hs ↦ hn (.inr (.inl hs))) fun hq ↦ hn (.inr (.inr (.inl hq)))
  · obtain ⟨e1, e2⟩ := msg_value I.hw I.h4 I.hE v
    rw [← e1, ← e2]
    exact esAt_two hE.wrap h.a h.b

/-- **`message_small`**, its stops refused allocations: `malloc`'s, `posix_memalign`'s contracts are for `Sr` bytes of stack, and the function needs `1440` more, `288` of them for `array::try_from_fn`'s frame below its own. -/
theorem message_small_stop (hp : Placed code k) (hf : Placed fnCode kf) (ha : Placed loCode ka) (hb : Placed hiCode kb) (hc : Placed eqCode kc) (hM : MallocSpec rt Sr) (hA : PosixMemalignSpec rt Sr) (hF : FreeSpec rt Sr)
    (hSr : Sr + 1440 ≤ S) (hS : 1728 ≤ S) (σ : RtState) (s : ProverAsm.Model.Table.Summand) (state : ProverAsm.Model.Table.State) (eqr : List LeanVM.Parameters.E) (half : Nat) (one : Bool) (inputs : BitVec 64 → Prop) :
    SpecOrStopIn AllocStop (Kraken.label! messageSmallLabel) (MessageSmallPre rt S σ s state eqr half one inputs) (MessageSmallPost rt S σ s state eqr half one) := fun m hm ↦ by
  obtain ⟨y, hE, I, v⟩ := inp_of (by omega) hm
  have X : Ctx rt S Sr σ m (reg m .rdi) y k kf ka kb kc := ⟨hE, I, hSr, hS, hM, hA, hF, hp, hf, ha, hb, hc⟩
  rw [show Kraken.label! messageSmallLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine (st_run X).mono fun st h ↦ ?_
  rcases h with ⟨σ', h⟩ | h
  · exact .inl ⟨h.pc, h.rsp, post_of hE I v h⟩
  · exact .inr ⟨h.atStop, h⟩

/-- **`message_small` meets its contract.** -/
theorem message_small (hp : Placed code k) (hf : Placed fnCode kf) (ha : Placed loCode ka) (hb : Placed hiCode kb) (hc : Placed eqCode kc) (hM : MallocSpec rt Sr) (hA : PosixMemalignSpec rt Sr) (hF : FreeSpec rt Sr)
    (hSr : Sr + 1440 ≤ S) (hS : 1728 ≤ S) : MessageSmallSpec rt S := fun σ s state eqr half one inputs m hm ↦
  (message_small_stop hp hf ha hb hc hM hA hF hSr hS σ s state eqr half one inputs m hm).mono fun st h ↦ h.imp_right fun h ↦ by
    rcases h.2 with h | ⟨h, -⟩
    · exact ⟨_, by simp [Statement.allocFailureEntries, handleAllocErrorLabel], h⟩
    · exact ⟨_, by simp [Statement.allocFailureEntries, rawVecHandleErrorLabel], h⟩

end

end

#guard_axioms message_small_stop
#guard_axioms message_small

end ProverAsm.Bus.X64.Table.Small
