module

public import ProverAsm.Bus.X64.Table.Jobs.ExpRun
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: its contract, proved

`expand_claims`: the trampoline meets `ExpandClaims`. Its walk has two segment ends: the call of `__tls_get_addr` (`ex_enter`), and that of `posix_memalign`, where the worker's slot is empty. The
claim then fills the new block and its slot; where the slot is filled the walk pauses in place of the second call. Both ways go on with `ex_tail`.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Table ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Exp
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.FoldGroup (MemsetR)
open ProverX64V3Clmul.Bus

@[expose] public section

/-- **At the call of `__tls_get_addr`.** -/
structure ExTls [Host] (k S : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 16)
  rsp : rspOf st.data = vsp m - 1888#64
  now : ExNow S y tb c m [] st.data.dmem
  top : (exCe S y tb c m).Top st.data
  df : st.data.df = false
  rbx : reg st.data .rbx = y.data
  r12 : reg st.data .r12 = reg m .rdx
  r14 : reg st.data .r14 = y.view
  r15 : reg st.data .r15 = reg m .rsi
  rdi : reg st.data .rdi = addrOf workerIdTlsIndexLabel

end

public section

theorem tls_call : callOk 15 "__tls_get_addr@PLT" = true := by decide +kernel

theorem wordAt_of_wAt {d : DataMem} {a : BitVec 64} {o v : Nat} (hv : v < 2 ^ 64) (h : WAt d a o (BitVec.ofNat 64 v)) : WordAt d (off a o) 8 v := by
  have e : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  refine wordAt_of_digits hv fun i hi ↦ ?_
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h i hi, Sym.byteOf, e, Nat.pow_mul]

theorem inWords_nil : InWords [] = fun _ ↦ False := by
  funext q
  simp [InWords]

variable [Host] {rt : Runtime} {S S' : Nat} {y : ExpandJob} {J : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData} {bs : List (BitVec 64 × Nat)} {d : DataMem} {k ke : Nat} {st st' : MachineState}

/-- Where the code's frame lies in the claim's stack. -/
theorem ExIn.nums (E : ExIn rt S S' y J e tb c m) : ∃ r : Nat, (r = 8 ∨ r = 24) ∧ (vsp m).toNat + 56 + r = (rspOf m).toNat ∧ ((vsp m).toNat + 8) % 32 = 0 ∧ S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 :=
  (exCe_ok E (E.now (Kept.refl _) (SameOutside.refl _ _))).nums

theorem ExIn.scr (E : ExIn rt S S' y J e tb c m) (q : BitVec 64) : scratchRet m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := ProverX64V3Clmul.KeccakGkr.scratchRet_iff E.stk.1 E.stk.2.1

/-- RSP at a call, as a number, and the callee's stack. -/
theorem ExIn.low (E : ExIn rt S S' y J e tb c m) (hsp : rspOf st.data = vsp m - 1888#64) : (rspOf st.data).toNat = (vsp m).toNat - 1888 ∧
    (∀ q, scratchRet st.data S' q ↔ (vsp m).toNat - 1888 - S' ≤ q.toNat ∧ q.toNat < (vsp m).toNat - 1880) ∧ ∀ q, scratch st.data S' q ↔ (vsp m).toNat - 1888 - S' ≤ q.toNat ∧ q.toNat < (vsp m).toNat - 1888 := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := E.nums
  have h5 := E.room
  have e1 : (rspOf st.data).toNat = (vsp m).toNat - 1888 := by rw [hsp]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 1888 ≤ _; omega)
  refine ⟨e1, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega), e1]
    omega
  · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega), e1]

/-- **The code calls by the rule**, with `S'` bytes of its stack left. -/
theorem ex_heap (E : ExIn rt S S' y J e tb c m) (N : ExNow S y tb c m bs st.data.dmem) (hsp : rspOf st.data = vsp m - 1888#64) (df : st.data.df = false) : HeapCall rt S S' m st := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := E.nums
  have h5 := E.room
  obtain ⟨e1, sr, -⟩ := E.low hsp
  have sub : ∀ q, scratchRet st.data S' q → scratchRet m S q := fun q hq ↦ (E.scr q).2 (by have := (sr q).1 hq; omega)
  exact ⟨E.budget, ⟨by omega, by omega, fun i hi ↦ N.map _ (.inr (.inr (.inl (sub _ (inRange_ofNat hi (by omega))))))⟩, sub, .of (by omega) df⟩

/-- **After a call the claim's bytes are as they were**, but for the bytes `X` of its stack. -/
theorem ExNow.back (E : ExIn rt S S' y J e tb c m) (N : ExNow S y tb c m bs st.data.dmem) (hsp : rspOf st.data = vsp m - 1888#64) {X : BitVec 64 → Prop} (hX : ∀ q, X q → scratchRet m S q)
    (hb : CallBack S S' (RdNum True tb (InRegions y.objs)) (y.K.Wr y.W m c) m bs X st st') : ExNow S y tb c m bs st'.data.dmem := by
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := E.nums
  have h5 := E.room
  obtain ⟨e1, sr, sc⟩ := E.low hsp
  refine ⟨fun q hq ↦ hb.mapped q hq (N.map q hq), fun q hq ↦ ?_, N.blocks⟩
  have hn : ¬ scratchRet m S q := hq.elim (fun h ↦ (E.rd h).2.1) fun h ↦ (E.wr h).2
  refine (hb.mem q ?_ (fun h ↦ hn ((E.scr q).2 (by have := (sc q).1 h; omega))) fun h ↦ hn (hX q h)).trans (N.same q hq)
  rcases hq with (h | h | h) | h
  exacts [.inl (.inl h), .inl (.inr ⟨trivial, h⟩), .inr (.inr (.inr (.inl h))), .inr (.inl h)]

/-- The frame after a call. -/
theorem fr_back (E : ExIn rt S S' y J e tb c m) (hsp : rspOf st.data = vsp m - 1888#64) {X : BitVec 64 → Prop} (hb : CallBack S S' (RdNum True tb (InRegions y.objs)) (y.K.Wr y.W m c) m bs X st st') {q : BitVec 64}
    (h1 : (vsp m).toNat - 1880 ≤ q.toNat) (h2 : q.toNat < (rspOf m).toNat + 8) (h3 : ¬ X q) : st'.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨r, hr, h4, h5, h6, h7⟩ := E.nums
  have h8 := E.room
  obtain ⟨e1, sr, sc⟩ := E.low hsp
  exact hb.mem q (.inr (.inr (.inl ((E.scr q).2 (by omega))))) (fun h ↦ by have := (sc q).1 h; omega) h3

/-- The saved registers after a call. -/
theorem top_back (E : ExIn rt S S' y J e tb c m) (T : (exCe S y tb c m).Top st.data) (hsp : rspOf st.data = vsp m - 1888#64) {X : BitVec 64 → Prop} (hX : ∀ q, X q → q.toNat < (vsp m).toNat)
    (hb : CallBack S S' (RdNum True tb (InRegions y.objs)) (y.K.Wr y.W m c) m bs X st st') : (exCe S y tb c m).Top st'.data := by
  obtain ⟨r, hr, h4, h5, h6, h7⟩ := E.nums
  refine T.congr (exCe_ok E (E.now (Kept.refl _) (SameOutside.refl _ _))) (hb.regs .rbp rfl) fun q h1 h2 ↦ ?_
  have h1 : (rspOf m).toNat - 48 ≤ q.toNat := h1
  exact fr_back E hsp hb (by omega) h2 fun h ↦ by have := hX q h; omega

/-- The slot holds the same blocks as at the entry, as long as the claim has not written it. -/
theorem ex_mid (E : ExIn rt S S' y J e tb c m) (N : ExNow S y tb c m bs d) (bs' : List (BitVec 64 × Nat)) : SlotMid y.K c.worker (y.K.H c.worker m.dmem) bs' d := by
  have h : y.K.H c.worker d = y.K.H c.worker m.dmem := (expand_use y J e E.job E.places).blocks _ _ _ fun q hq ↦ N.same q (.inr (.inl (.inl hq)))
  unfold SlotMid
  rw [h]
  exact ⟨fun _ h ↦ h, fun _ h ↦ .inl h⟩

/-- **From the entry to the call of `__tls_get_addr`.** -/
theorem ex_enter (E : ExIn rt S S' y J e tb c m) (hpl : NativeRustcX64.Placed Closure6Closure0Closure1.code k) : Eventually (exTr rt S y tb c m []) (ExTls k S y tb c m) ⟨m, Host.addrOf (k + 0)⟩ := by
  have N0 : ExNow S y tb c m [] m.dmem := E.now (Kept.refl _) (SameOutside.refl _ _)
  have K0 := exCe_ok E N0
  have h5 := E.room
  have V0 : y.Sees e tb c ((exCe S y tb c m).e m.dmem) := ex_sees E rfl (fun _ h ↦ .inl h) (by show 1928 ≤ S; omega) fun _ _ ↦ rfl
  have F := ex_fx E.job V0 E.places
  have K0' := K0
  rw [inWords_nil] at K0'
  refine prologue K0' (exCe_liftE _) hpl E.rdi F.oD F.d0 fun s1 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 ↦ ?_
  have N1 : ExNow S y tb c m [] s1.data.dmem := E.now q5 (q6.mono fun _ h ↦ BarFix.toRet h)
  have K1 := exCe_ok E N1
  have A1 := K1.atX (k := k) (i := 15) rfl q1 q2
  refine call_m (exCe_lift K1) hpl tls_call A1 fun s2 r1 r2 r3 r4 r5 r6 r7 ↦ .done _ ?_
  have r3 : rspOf s2.data = vsp m - 1888#64 := r3.trans (congrArg (· - 1888#64) (rsp_set _ _ _))
  have r7 : SameOutside s1.data.dmem s2.data.dmem (InRange (vsp m - 1888#64) 8) := r7.mono fun q h ↦ by rwa [show rspOf ((exCe S y tb c m).v (InWords []) s1.data.dmem).m0 = vsp m from rsp_set _ _ _] at h
  obtain ⟨r, hr, h1, h2, h3, h4⟩ := E.nums
  have eb : (vsp m - 1888#64).toNat = (vsp m).toNat - 1888 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 1888 ≤ _; omega)
  have i8 : ∀ q, InRange (vsp m - 1888#64) 8 q → (vsp m).toNat - 1888 ≤ q.toNat ∧ q.toNat < (vsp m).toNat - 1880 := fun q hq ↦ by
    have := (Sym.inRange_iff (show (vsp m - 1888#64).toNat + 8 ≤ 2 ^ 64 by omega)).1 hq
    omega
  refine ⟨r1, r2, r3, E.now (q5.trans r6) fun q hq ↦ ?_, q3.congr K1 (r4 _ (by decide)) fun q h6 h7 ↦ r7 q fun h ↦ ?_, r5.trans q4, (r4 _ (by decide)).trans q7, (r4 _ (by decide)).trans q8, (r4 _ (by decide)).trans q9, (r4 _ (by decide)).trans q10,
    (r4 _ (by decide)).trans q11⟩
  · exact (r7 q fun h ↦ hq ((E.scr q).2 (by have := i8 q h; omega))).trans (q6 q fun h ↦ hq (BarFix.toRet h))
  · have h6 : (rspOf m).toNat - 48 ≤ q.toNat := h6
    have := i8 q h
    omega

/-- `memset` in a step that may do more. -/
theorem memset_up {Rd Rd' Wr Wr' : BitVec 64 → Prop} (h1 : ∀ q, Rd q → Rd' q) (h2 : ∀ q, Wr q → Wr' q) (hS : rt.budget ≤ S') : MemsetR (RunStepIn Host.exe rt.loose Rd' Wr') Rd Wr S' :=
  fun m hm ↦ ev_mono h1 h2 (ProverX64V3Clmul.KeccakGkr.StepSums.memsetIn rt Rd Wr hS m hm)

theorem ExIn.stop (E : ExIn rt S S' y J e tb c m) : c.stop < 2 ^ 64 := by
  have hb := E.job.large
  have hs := E.job.stateEnd
  unfold NoWrap at hs
  have q0 : y.blocks ≤ y.side := Nat.le_mul_of_pos_right _ E.job.width
  have h : c.stop ≤ (y.blocks + 16 - 1) / 16 := E.claim.2.1
  omega

theorem ExIn.idx (_ : ExIn rt S S' y J e tb c m) : (addrOf workerIdTlsIndexLabel, 16) ∈ y.objs := ExpandJob.mem_four (y := y) (r := workerIdx) (by simp)

theorem ExIn.frame (_ : ExIn rt S S' y J e tb c m) (bs : List (BitVec 64 × Nat)) (d : DataMem) : rspOf ((exCe S y tb c m).v (InWords bs) d).m0 = vsp m := rsp_set _ _ _

/-- The slot's word in the frame, in another memory with the same frame. -/
theorem ExIn.f40 (E : ExIn rt S S' y J e tb c m) {bs' : List (BitVec 64 × Nat)} {d' : DataMem} {s s' : MachineData} {v : BitVec 64} (h : FV ((exCe S y tb c m).v (InWords bs) d) s 40 v)
    (hd : ∀ q : BitVec 64, (vsp m).toNat - 1840 ≤ q.toNat → q.toNat < (vsp m).toNat - 1832 → s'.dmem.get? q = s.dmem.get? q) : FV ((exCe S y tb c m).v (InWords bs') d') s' 40 v := by
  obtain ⟨r, hr, v1, v2, v3, v4⟩ := E.nums
  have h5 := E.room
  refine Eq.trans ?_ h
  show word s'.dmem (rspOf ((exCe S y tb c m).v (InWords bs') d').m0 - 1912#64 + 72#64) = word s.dmem (rspOf ((exCe S y tb c m).v (InWords bs) d).m0 - 1912#64 + 72#64)
  rw [E.frame, E.frame, show vsp m - 1912#64 + 72#64 = vsp m - 1840#64 by bv_omega]
  have e0 : (vsp m - 1840#64).toNat = (vsp m).toNat - 1840 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 1840 ≤ _; omega)
  unfold word
  rw [loadInt_congr fun i hi' ↦ ?_]
  have e1 : (vsp m - 1840#64 + BitVec.ofNat 64 i).toNat = (vsp m).toNat - 1840 + i := by rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e0]
  exact hd _ (by omega) (by omega)

/-- **Back from the call of `__tls_get_addr`.** -/
structure ExBack (k S : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 16)
  rsp : rspOf st.data = vsp m - 1880#64
  now : ExNow S y tb c m [] st.data.dmem
  top : (exCe S y tb c m).Top st.data
  df : st.data.df = false
  rax : reg st.data .rax = tb
  rbx : reg st.data .rbx = y.data
  r12 : reg st.data .r12 = reg m .rdx
  r14 : reg st.data .r14 = y.view
  r15 : reg st.data .r15 = reg m .rsi

/-- **At the worker's slot**, whose address is in the frame. -/
structure ExSlot (k S : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) (i : Nat) (d : DataMem) (st : MachineState) : Prop where
  at' : AtX ((exCe S y tb c m).v (InWords []) d) k i st
  now : ExNow S y tb c m [] st.data.dmem
  top : (exCe S y tb c m).Top st.data
  df : st.data.df = false
  rcx : reg st.data .rcx = y.run
  r12 : reg st.data .r12 = reg m .rdx
  r13 : reg st.data .r13 = y.mrc
  r15 : reg st.data .r15 = reg m .rsi
  f40 : FV ((exCe S y tb c m).v (InWords []) d) st.data 40 (y.slot c.worker)
  reads : ∀ q, ((exCe S y tb c m).v (InWords []) d).R q → st.data.dmem.get? q = d.get? q

/-- **At the call of `posix_memalign`.** -/
structure ExSize (k S : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "posix_memalign"
  ret : retOf st.data = Host.addrOf (k + 1281)
  rsp : rspOf st.data = vsp m - 1888#64
  rdi : reg st.data .rdi = vsp m - 1696#64
  rsi : reg st.data .rsi = 32#64
  rdx : (reg st.data .rdx).toNat = 2048 * y.n
  r14 : reg st.data .r14 = BitVec.ofNat 64 (32 * y.n)
  r12 : reg st.data .r12 = reg m .rdx
  r13 : reg st.data .r13 = y.mrc
  r15 : reg st.data .r15 = reg m .rsi
  df : st.data.df = false
  top : (exCe S y tb c m).Top st.data
  now : ExNow S y tb c m [] st.data.dmem
  f40 : FV ((exCe S y tb c m).v (InWords []) d) st.data 40 (y.slot c.worker)

theorem ex_back (E : ExIn rt S S' y J e tb c m) (A : ExTls k S y tb c m st) (b : CallBack S S' (RdNum True tb (InRegions y.objs)) (y.K.Wr y.W m c) m [] (fun _ ↦ False) st st')
    (ax : reg st'.data .rax = tb + BitVec.ofNat 64 (wordOf st.data.dmem (reg st.data .rdi + 8#64) 8)) : ExBack k S y tb c m st' := by
  refine ⟨b.pc.trans A.ret, ?_, A.now.back E A.rsp (fun _ h ↦ h.elim) b, top_back E A.top A.rsp (fun _ h ↦ h.elim) b, b.df, ?_, (b.regs _ rfl).trans A.rbx, (b.regs _ rfl).trans A.r12, (b.regs _ rfl).trans A.r14, (b.regs _ rfl).trans A.r15⟩
  · rw [b.rsp, A.rsp]
    bv_omega
  · have hx : wordOf st.data.dmem (reg st.data .rdi + 8#64) 8 = 0 := by
      rw [A.rdi]
      refine (E.job.idx.of_agree fun i hi ↦ ?_).2
      have hq : InRegions y.objs (addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) := ⟨_, E.idx, inRange_at (o := 8) _ (by dsimp only; clear * - hi; omega) (by dsimp only; decide)⟩
      exact (A.now.same _ (.inl (.inl hq))).trans (E.reads _ ⟨.inl hq, fun h ↦ (E.places.slot _ E.claim.2.2 _ h).2.2 hq⟩)
    rw [ax, hx]
    exact BitVec.add_zero _

/-- A stretch that writes the frame alone keeps the claim's other bytes. -/
theorem ExNow.did (E : ExIn rt S S' y J e tb c m) (K : (exCe S y tb c m).Ok (InWords bs) d) (N : ExNow S y tb c m [] st.data.dmem) {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} (D : Did ((exCe S y tb c m).v (InWords bs) d) pc ch L (fun _ ↦ False) st st')
    (hL : ∀ q ∈ L, q.2 ≤ 1920) : ExNow S y tb c m [] st'.data.dmem :=
  ⟨fun q hq ↦ D.kept q (N.map q hq), fun q hq ↦ (D.same q fun h ↦ h.elim id fun ⟨z, hz, h⟩ ↦ (hq.elim (fun h ↦ (E.rd h).2.1) fun h ↦ (E.wr h).2) (K.sub (frR_scr K.good (hL z hz) h)).1).trans (N.same q hq), N.blocks⟩

/-- **To the worker's slot**, whose first word is `w`. -/
theorem ex_find (E : ExIn rt S S' y J e tb c m) (hpl : NativeRustcX64.Placed Closure6Closure0Closure1.code k) (B : ExBack k S y tb c m st) {w : BitVec 64} (tg : WAt m.dmem (y.slot c.worker) 0 w) {P : MachineState → Prop}
    (ct : ∀ st', ExSlot k S y tb c m (if w = 18446744073709551615#64 then 1250 else 36) st.data.dmem st' → Eventually (exTr rt S y tb c m []) P st') : Eventually (exTr rt S y tb c m []) P st := by
  have K := exCe_ok E B.now
  have F := ex_fx E.job (exCe_sees E B.now) E.places
  have A := K.atX (k := k) (i := 16) rfl B.pc B.rsp
  have tg' : WAt st.data.dmem (y.slot c.worker) 0 w := tg.of_agree fun i hi ↦ B.now.same _ (.inr (.inl (.inl (inRange_ofNat (by clear * - hi; omega) (by decide)))))
  refine find_slotX (exCe_lift K) hpl F A (congrArg (· + _) B.rax) B.rbx B.r14 (fun _ _ ↦ rfl) E.claim.1 E.stop (B.r12.trans (Exp.of_toNat E.rdx)) (B.r15.trans (Exp.of_toNat E.rsi)) tg' fun s D q1 q2 q3 ↦ ct s ?_
  have hL : ∀ q ∈ [(72, 80)], q.2 ≤ 1920 := by decide
  exact ⟨A.next D (by simp [slotCh]), B.now.did E K D hL, B.top.did K D (by simp [slotCh]) hL fun _ h ↦ h.elim, D.df.trans B.df, q2, (D.regs _ (by simp [slotCh])).trans B.r12, q1, (D.regs _ (by simp [slotCh])).trans B.r15, q3,
    fun q hq ↦ D.read K.good hL (fun _ h ↦ h.elim) hq⟩

/-- **To the allocation of the scratch.** -/
theorem ex_size (E : ExIn rt S S' y J e tb c m) (hpl : NativeRustcX64.Placed Closure6Closure0Closure1.code k) (N : ExNow S y tb c m [] d) (B : ExSlot k S y tb c m 1250 d st) : Eventually (exTr rt S y tb c m []) (ExSize k S y tb c m d) st := by
  have K := exCe_ok E N
  have F := ex_fx E.job (exCe_sees E N) E.places
  have nl := E.job.colsFew
  refine size_step (exCe_lift K) hpl F B.at' B.rcx B.reads fun s D t1 t2 t3 t4 t5 t6 ↦ .done _ ?_
  have hL : ∀ q ∈ [(24, 32), (216, 224), (928, 992)], q.2 ≤ 1920 := by decide
  rw [E.frame] at t2 t3
  refine ⟨D.pc, t1, t2, t3.trans (by clear * -; bv_omega), t4, ?_, t6, (D.regs _ (by simp [allocCh])).trans B.r12, (D.regs _ (by simp [allocCh])).trans B.r13, (D.regs _ (by simp [allocCh])).trans B.r15, D.df.trans B.df, B.top.did K D (by simp [allocCh]) hL fun _ h ↦ h.elim,
    B.now.did E K D hL, B.f40.did D K.good rfl (fun _ h ↦ h.elim) (by decide)⟩
  rw [t5, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (show 2048 * y.n < 2 ^ 64 by clear * - nl; omega)

/-- **The claim fills its new block and the slot**, and goes on to its return. -/
theorem ex_fill (E : ExIn rt S S' y J e tb c m) (hpl : NativeRustcX64.Placed Closure6Closure0Closure1.code k) (hpe : NativeRustcX64.Placed ExpandClosure2.code ke) (h0 : WordAt m.dmem (y.slot c.worker) 8 (2 ^ 64 - 1)) (Z : ExSize k S y tb c m d st)
    (b : CallBack S S' (RdNum True tb (InRegions y.objs)) (y.K.Wr y.W m c) m [] (InRange (reg st.data .rdi) 8) st st') (hX : ∀ q, InRange (reg st.data .rdi) 8 q → (vsp m).toNat - 1696 ≤ q.toNat ∧ q.toNat < (vsp m).toNat - 1688) {p : BitVec 64} (hf : (reg st'.data .rax).setWidth 32 = 0)
    (hp : WordAt st'.data.dmem (reg st.data .rdi) 8 p.toNat) (nb : NewBlock S (RdNum True tb (InRegions y.objs)) (y.K.Wr y.W m c) m [] st'.data.dmem p (2048 * y.n)) (aP : p.toNat % 32 = 0) :
    Eventually (exTr rt S y tb c m [(p, 2048 * y.n)]) (SlotEnd y.K y.Q c m [(p, 2048 * y.n)]) st' := by
  have hi := E.job
  have np := hi.colsPos
  have nl := hi.colsFew
  have hb : ∀ q, InWords [(p, 2048 * y.n)] q → InRange p (2048 * y.n) q := fun q ⟨b, hb, hq⟩ ↦ by obtain rfl := List.mem_singleton.1 hb; exact hq
  have N0 := Z.now.back E Z.rsp (fun q hq ↦ by
    obtain ⟨r, hr, v1, v2, v3, v4⟩ := E.nums
    have h5 := E.room
    have := hX q hq
    exact (E.scr q).2 (by clear * - this hr v1 v3 v4 h5; omega)) b
  have N : ExNow S y tb c m [(p, 2048 * y.n)] st'.data.dmem := by
    refine ⟨fun q hq ↦ ?_, N0.same, fun q hq ↦ nb.off q (hb q hq)⟩
    rcases hq with h | h | h | h | h
    exacts [N0.map q (.inl h), N0.map q (.inr (.inl h)), N0.map q (.inr (.inr (.inl h))), N0.map q (.inr (.inr (.inr (.inl h)))), BarFix.mapped nb.mapped (hb q h)]
  have K := exCe_ok E N
  have V := exCe_sees E N
  have F := ex_fx hi V E.places
  have sp : rspOf st'.data = vsp m - 1880#64 := by rw [b.rsp, Z.rsp]; clear * -; bv_omega
  have A := K.atX (k := k) (i := 1281) rfl (b.pc.trans Z.ret) sp
  have T := top_back E Z.top Z.rsp (fun q hq ↦ by
    obtain ⟨r, hr, v1, v2, v3, v4⟩ := E.nums
    have h5 := E.room
    have := hX q hq
    clear * - this hr v1 v3 v4 h5; omega) b
  have dP : ∀ q, InRange p (2048 * y.n) q → ¬ y.W c q := fun q hq hw ↦ nb.off q hq (.inr (.inl (.inl hw)))
  have oP : WObj ((exCe S y tb c m).v (InWords [(p, 2048 * y.n)]) st'.data.dmem) p (2048 * y.n) := ⟨nb.noWrap, nb.pos, fun i hi' ↦ .inr ⟨_, List.mem_singleton.2 rfl, inRange_ofNat hi' (by dsimp only; clear * - nl; omega)⟩⟩
  have oS := (ex_slot hi V).1
  have ap : Apart p (2048 * y.n) (y.slot c.worker) 1184 := apart_of_disj oP.1 oS.1 oP.2.1 (by decide) fun q hq hq' ↦ dP q hq (.inl hq')
  have f184 : FV ((exCe S y tb c m).v (InWords [(p, 2048 * y.n)]) st'.data.dmem) st'.data 184 p := by
    show word st'.data.dmem (rspOf ((exCe S y tb c m).v (InWords [(p, 2048 * y.n)]) st'.data.dmem).m0 - 1912#64 + 216#64) = p
    rw [E.frame, show vsp m - 1912#64 + 216#64 = reg st.data .rdi by rw [Z.rdi]; clear * -; bv_omega]
    have := (wAt_of_wordAt (o := 0) (by rw [off_zero']; exact hp)).word
    rwa [show reg st.data .rdi + BitVec.ofNat 64 0 = reg st.data .rdi from BitVec.add_zero _, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have f40 : FV ((exCe S y tb c m).v (InWords [(p, 2048 * y.n)]) st'.data.dmem) st'.data 40 (y.slot c.worker) := E.f40 Z.f40 fun q h1 h2 ↦ by
    obtain ⟨r, hr, v1, v2, v3, v4⟩ := E.nums
    have h5 := E.room
    have h3 : (vsp m).toNat - 1880 ≤ q.toNat := Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1
    have h4 : q.toNat < (rspOf m).toNat + 8 := by clear * - h2 v1; omega
    refine fr_back E Z.rsp b h3 h4 fun h ↦ ?_
    have h6 := (hX q h).1
    clear * - h6 h2 hr v1 v3 h5
    omega
  have hS : S' + 1888 ≤ S - 80 := by have := E.room; clear * - this; omega
  refine fill_step (exCe_lift K) hpl (memset_up (exCe_rd K) (exCe_wr K) E.budget) hS A b.df (fun _ _ ↦ rfl) F.oG F.g0 np nl nb.ne oP aP oS ap hf f184 f40 ((b.regs _ rfl).trans Z.r14) E.claim.1 E.stop
    ((b.regs _ rfl).trans (Z.r12.trans (Exp.of_toNat E.rdx))) ((b.regs _ rfl).trans (Z.r15.trans (Exp.of_toNat E.rsi))) fun s D A' z0 z8 z16 p1 p2 p3 ↦ ?_
  have hV : ∀ a, InRange p (2048 * y.n) a ∨ InRange (y.slot c.worker) 1184 a ∨ Low ((exCe S y tb c m).v (InWords [(p, 2048 * y.n)]) st'.data.dmem) a →
      ((exCe S y tb c m).v (InWords [(p, 2048 * y.n)]) st'.data.dmem).O a ∨ Low ((exCe S y tb c m).v (InWords [(p, 2048 * y.n)]) st'.data.dmem) a := fun a h ↦ by
    rcases h with h | h | h
    exacts [.inl (obj_in oP h), .inl (obj_in oS h), .inr h]
  have hL : ∀ q ∈ [(0, 32)], q.2 ≤ 1920 := by decide
  have l32 : 32 * y.n < 2 ^ 64 := by clear * - nl; omega
  have sv : y.ScratchVec c.worker s.data.dmem p := by
    refine ⟨?_, wordAt_of_wAt p.isLt (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact z8), wordAt_of_wAt l32 z16, aP⟩
    have := wordAt_of_wAt l32 z0
    rwa [off_zero'] at this
  exact ex_tail E N hpl hpe oP dP (.inr ⟨ite_eq_left h0.2, rfl⟩) A' (D.df.trans b.df) (T.did K D (by simp [fillCh]) hL hV) (fun q hq ↦ readL D K.good hL hV hq) ((D.regs _ (by simp [fillCh])).trans ((b.regs _ rfl).trans Z.r12))
    ((D.regs _ (by simp [fillCh])).trans ((b.regs _ rfl).trans Z.r13)) ((D.regs _ (by simp [fillCh])).trans ((b.regs _ rfl).trans Z.r15)) (f40.didL D K.good rfl hV (by decide)) sv p1 p2 p3 fun ks hk ↦ acc_zero hk h0 ⟨np, nl⟩

/-- The rest of a claim's walk, with `n` segment ends before its last segment. -/
abbrev ExGo (rt : Runtime) (S : Nat) (y : ExpandJob) (tb : BitVec 64) (c : Claim) (m : MachineData) (stp : MachineState → Prop) : Nat → List (BitVec 64 × Nat) → MachineState → Prop :=
  AllocGo rt S tb (RdNum True tb (InRegions y.objs)) (y.K.Wr y.W m c) m (SlotMid y.K c.worker (y.K.H c.worker m.dmem)) stp (SlotEnd y.K y.Q c m)

/-- **The worker's first claim.** -/
theorem ex_first (E : ExIn rt S S' y J e tb c m) (hpl : NativeRustcX64.Placed Closure6Closure0Closure1.code k) (hpe : NativeRustcX64.Placed ExpandClosure2.code ke) {stp : MachineState → Prop} (hst : ∀ st, ClaimNull (expandCalls k) st → stp st)
    (h0 : WordAt m.dmem (y.slot c.worker) 8 (2 ^ 64 - 1)) (B : ExBack k S y tb c m st) : ExGo rt S y tb c m stp 1 [] st := by
  have tg : WAt m.dmem (y.slot c.worker) 0 18446744073709551615#64 := wAt_of_wordAt (o := 0) (by rw [off_zero']; exact h0)
  rw [ExGo, AllocGo]
  refine (run_kept (ex_find E hpl B tg fun s Q ↦ ex_size E hpl B.now (by rwa [ite_eq_left rfl] at Q))).monoR fun s ⟨Z, w1, w2⟩ ↦ .inr ⟨⟨w1, w2⟩, ?_⟩
  obtain ⟨r, hr, v1, v2, v3, v4⟩ := E.nums
  have h5 := E.room
  have e4 : (reg s.data .rdi).toNat = (vsp m).toNat - 1696 := by
    rw [Z.rdi]
    exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 1696 ≤ _; clear * - hr v1 v3 h5; omega)
  have nw : NoWrap (reg s.data .rdi) 8 := by unfold NoWrap; clear * - e4 v1 v4; omega
  have o8 : ∀ q, InRange (reg s.data .rdi) 8 q → (vsp m).toNat - 1696 ≤ q.toNat ∧ q.toNat < (vsp m).toNat - 1688 := fun q hq ↦ by
    have := (Sym.inRange_iff nw).1 hq
    clear * - this e4 hr v1 v3 h5; omega
  obtain ⟨-, sr, -⟩ := E.low Z.rsp
  refine .memalign (ex_heap E Z.now Z.rsp Z.df) Z.pc ⟨5, by decide, by rw [Z.rsi]; rfl⟩ (by rw [Z.rdx]; have := E.job.colsPos; clear * - this; omega) nw (fun q hq ↦ ?_) fun s' bs' b hres ↦ ?_
  · have h := o8 q hq
    exact ⟨.inr (.inl ((E.scr q).2 (by clear * - h hr v1 v3 v4 h5; omega))), fun h' ↦ by have := (sr q).1 h'; clear * - h this hr v1 v3 h5; omega⟩
  have N := Z.now.back E Z.rsp (fun q hq ↦ (E.scr q).2 (by have h := o8 q hq; clear * - h hr v1 v3 v4 h5; omega)) b
  refine ⟨ex_mid E N _, ?_⟩
  rw [AllocGo]
  rcases hres with ⟨hf, rfl, hR⟩ | ⟨hf, p, hpw, nb, hal, rfl⟩
  · have K := exCe_ok E N
    have sp : rspOf s'.data = vsp m - 1880#64 := by rw [b.rsp, Z.rsp]; clear * -; bv_omega
    exact Eventually.monoR (Eventually.of_imp (exCe_lift K) (fail_step hpl (K.atX rfl (b.pc.trans Z.ret) sp) hf hR)) fun s h ↦ .inl (hst s h)
  · rw [Z.rdx] at nb ⊢
    exact (run_kept (ex_fill E hpl hpe h0 Z b o8 hf hpw nb (by rwa [Z.rsi] at hal))).monoR fun _ ⟨h1, h2, h3⟩ ↦ .inr ⟨⟨h2, h3⟩, h1⟩

/-- **A later claim of the worker**, which finds the scratch in the slot. -/
theorem ex_later (E : ExIn rt S S' y J e tb c m) (hpl : NativeRustcX64.Placed Closure6Closure0Closure1.code k) (hpe : NativeRustcX64.Placed ExpandClosure2.code ke) {stp : MachineState → Prop} (h0 : ¬ WordAt m.dmem (y.slot c.worker) 8 (2 ^ 64 - 1))
    (B : ExBack k S y tb c m st) : ExGo rt S y tb c m stp 1 [] st := by
  have nl := E.job.colsFew
  obtain ⟨ks, hI⟩ := E.slot
  obtain ⟨p, u1, u2, u3, hsv, p1, p2, p3, hv⟩ := exp_start hI h0
  have hH := held_of hsv nl
  have tg : WAt m.dmem (y.slot c.worker) 0 (BitVec.ofNat 64 (32 * y.n)) := wAt_of_wordAt (o := 0) (by rw [off_zero']; exact hsv.1)
  have hw : ¬ BitVec.ofNat 64 (32 * y.n) = 18446744073709551615#64 := fun h ↦ by
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
    clear * - h nl; omega
  refine AllocGo.runs (ex_find E hpl B tg fun s Q ↦ .done _ (.inr ?_))
  rw [ite_eq_right hw] at Q
  refine AllocGo.pad (k := 0) 1 s fun d' hd ↦ ?_
  have N : ExNow S y tb c m [] d' := by
    refine ⟨fun q hq ↦ by rw [hd q hq]; exact Q.now.map q hq, fun q hq ↦ (hd q ?_).trans (Q.now.same q hq), Q.now.blocks⟩
    rcases hq with (h | h | h) | h
    exacts [.inl (.inl h), .inl (.inr ⟨trivial, h⟩), .inr (.inr (.inr (.inl h))), .inr (.inl h)]
  refine ⟨ex_mid E N _, ?_⟩
  rw [AllocGo]
  have K := exCe_ok E N
  have A := K.atX (k := k) (i := 36) (st := ⟨{ s.data with dmem := d' }, s.pc⟩) rfl Q.at'.pc (Q.at'.rsp.trans (congrArg (· - 1880#64) (E.frame _ _)))
  have inS : ∀ q, scratchRet m S q → d'.get? q = s.data.dmem.get? q := fun q h ↦ hd q (.inr (.inr (.inl h)))
  have sl : ∀ i < 1184, d'.get? (y.slot c.worker + BitVec.ofNat 64 i) = m.dmem.get? (y.slot c.worker + BitVec.ofNat 64 i) := fun i hi ↦ N.same _ (.inr (.inl (.inl (inRange_ofNat hi (by decide)))))
  have hm : (p, 2048 * y.n) ∈ y.K.H c.worker m.dmem := by rw [hH]; exact List.mem_singleton.2 rfl
  have hel := E.held.each _ hm
  have oP : WObj ((exCe S y tb c m).v (InWords []) d') p (2048 * y.n) := ⟨hel.2.2.2.1, hel.2.1, fun i hi ↦ .inl (.inr ⟨_, hm, inRange_ofNat hi (by dsimp only; clear * - nl; omega)⟩)⟩
  have pA : ∀ {o : Nat} {u : Nat → F192Unreduced}, o + 384 ≤ 1184 → ProdW m.dmem (off (y.slot c.worker) o) u → ProdW d' (off (y.slot c.worker) o) u := fun {o u} ho h ↦ ProdW.agree h fun i hi ↦ by
    show d'.get? (y.slot c.worker + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m.dmem.get? (y.slot c.worker + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sl _ (by clear * - ho hi; omega)
  obtain ⟨r, hr, v1, v2, v3, v4⟩ := E.nums
  have h5 := E.room
  have f40 : FV ((exCe S y tb c m).v (InWords []) d') { s.data with dmem := d' } 40 (y.slot c.worker) := E.f40 Q.f40 fun q h1 h2 ↦ inS q ((E.scr q).2 (by clear * - h1 h2 hr v1 v3 h5; omega))
  have T : (exCe S y tb c m).Top { s.data with dmem := d' } := Q.top.congr K rfl fun q h6 h7 ↦ inS q ((E.scr q).2 (by
    have h6 : (rspOf m).toNat - 48 ≤ q.toNat := h6
    have h7 : q.toNat < (rspOf m).toNat + 8 := h7
    clear * - h6 h7 h5; omega))
  exact (run_kept (ex_tail E N hpl hpe (st := ⟨{ s.data with dmem := d' }, s.pc⟩) (p := p) oP (fun q hq hw ↦ hel.2.2.2.2.2 q hq (.inr (.inl hw))) (.inl ⟨hH, rfl⟩) A Q.df T (fun _ _ ↦ rfl) Q.r12 Q.r13 Q.r15 f40
    (scr_agree hsv fun i hi ↦ sl i (by clear * - hi; omega)) (pA (by decide) p1) (pA (by decide) p2) (pA (by decide) p3) hv)).monoR fun _ ⟨h1, h2, h3⟩ ↦ .inr ⟨⟨h2, h3⟩, h1⟩

/-- **A claim's walk.** -/
theorem ex_go (E : ExIn rt S S' y J e tb c m) (hpl : NativeRustcX64.Placed Closure6Closure0Closure1.code k) (hpe : NativeRustcX64.Placed ExpandClosure2.code ke) {stp : MachineState → Prop} (hst : ∀ st, ClaimNull (expandCalls k) st → stp st) :
    ExGo rt S y tb c m stp 2 [] ⟨m, Host.addrOf (k + 0)⟩ := by
  rw [ExGo, AllocGo]
  refine (run_kept (ex_enter E hpl)).monoR fun s ⟨A, w1, w2⟩ ↦ .inr ⟨⟨w1, w2⟩, ?_⟩
  refine .tls (ex_heap E A.now A.rsp A.df) A.pc (fun q hq ↦ .inl ⟨_, E.idx, by rwa [A.rdi] at hq⟩) (by rw [A.rdi]; exact E.places.noWrap _ E.idx) fun s' b ax ↦ ?_
  have B := ex_back E A b ax
  refine ⟨ex_mid E B.now _, ?_⟩
  by_cases h0 : WordAt m.dmem (y.slot c.worker) 8 (2 ^ 64 - 1)
  exacts [ex_first E hpl hpe hst h0 B, ex_later E hpl hpe h0 B]

/-- **`expand`'s job meets its contract.** -/
theorem expand_claims : ExpandClaims k ke := by
  intro hpl hpe y rt S S' tbs job cell J e stp h40 hst hE hi hp c hc m ks hpre hgot hnum hJ _ he hI hheld
  rw [hE.count] at hp hc
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, p10⟩ := hpre
  rw [hE.entry]
  exact ex_go ⟨hi, hp, hc, p1.trans hE.data, p2, p3, p4, p5, p10, hE.room, h40, hE.budget, p6, hgot, hnum trivial, hJ, he, ⟨ks, hI⟩, hheld⟩ hpl hpe hst

#guard_axioms expand_claims

end

end ProverAsm.Bus.X64.Table
