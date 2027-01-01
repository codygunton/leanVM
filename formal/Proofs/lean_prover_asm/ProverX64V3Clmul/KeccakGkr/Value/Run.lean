module

public import ProverX64V3Clmul.KeccakGkr.Value.Body
public import ProverAsm.Runtime.X64.CallRule
public import ProverX64V3Clmul.Hints.Find.Steps
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenAtInstanceClosure1
public meta import ProverX64V3Clmul.KeccakGkr.Value.Walks
import ProverAsm.Heavy

/-!
# `AtInstance::value`'s claim closure: a claim's walk

- `entry_go`: from the entry to the call of `__tls_get_addr`; `back`: what the call leaves; `head_go`: from its return to the first task's head, the
  accumulator made `Some(0)` if its tag was not `1`; `exit_go`: the return, the accumulator's bytes the claim's effect.
- `value_folds`: the claims fold into the workers' accumulators, as `ClaimRunTls.dispatch` asks.
- `value_run`: **the claim closure's contract** in the form `ClaimRunTls`, one call of `__tls_get_addr`, no block allocated. No claim stops, so the set of
  stops is free.
-/

namespace ProverX64V3Clmul.KeccakGkr.Value

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1
open ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.RowsSums (nv_lit nv_add nv_lt nv_eq nv_not nv_sub nv_mul nv_shl)
open ProverX64V3Clmul.Hints.FindProof (load_eq_wordOf)
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced pair pair_lanes lane_pair_zero lane_pair_one)

@[expose] public section

/-- At the call of `__tls_get_addr`. -/
structure AtTls [Host] (x : Cx) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 14)
  rsp : rspOf st.data = x.B
  df : st.data.df = false
  mem : Me x [] st.data.dmem
  slot : ∀ q, InRange x.sl 56 q → st.data.dmem.get? q = x.m0.dmem.get? q
  rdi : reg st.data .rdi = addrOf workerIdTlsIndex
  r14 : reg st.data .r14 = BitVec.ofNat 64 x.c.start
  r15 : reg st.data .r15 = x.E.env
  rbx : reg st.data .rbx = x.E.view

/-- After the call. -/
structure AtBack [Host] (x : Cx) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 14)
  rsp : rspOf st.data = x.B + 8#64
  df : st.data.df = false
  mem : Me x [] st.data.dmem
  slot : ∀ q, InRange x.sl 56 q → st.data.dmem.get? q = x.m0.dmem.get? q
  rax : reg st.data .rax = x.tb
  r14 : reg st.data .r14 = BitVec.ofNat 64 x.c.start
  r15 : reg st.data .r15 = x.E.env
  rbx : reg st.data .rbx = x.E.view

end

sym_walk w0 := run code (jumpTable code) cuts 0 s0
sym_walk w14 := run code (jumpTable code) cuts 14 s14
sym_walk w125 := run code (jumpTable code) cuts 125 s56

public section

/-! ## The regions of the pointer chain -/

section
variable [Kraken.Labels] {x : Cx} (hx : x.Ok)
include hx

theorem Cx.Ok.envR : Rg x (x.E.env, 16) := rg (by decide) hx.inv.noWrap.1 (map_words hx.inv.env) fun _ h ↦ .inl h

theorem Cx.Ok.viewR : Rg x (x.E.view, 24) := rg (by decide) hx.inv.noWrap.2.1 (map_words hx.inv.view) fun _ h ↦ .inr (.inl h)

theorem Cx.Ok.runR : Rg x (x.E.run, 24) := rg (by decide) hx.inv.noWrap.2.2.1 hx.inv.run.2 fun _ h ↦ .inr (.inr (.inl h))

theorem Cx.Ok.refR : Rg x (x.E.foldRef, 8) :=
  rg (by decide) hx.inv.noWrap.2.2.2.1 hx.inv.foldRef.1 fun _ h ↦ .inr (.inr (.inr (.inl h)))

theorem Cx.Ok.chunkR : Rg x (x.E.chunkP, 8) :=
  rg (by decide) hx.inv.noWrap.2.2.2.2.2.1 hx.inv.chunk.1 fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inl h)))))

omit hx in
/-- The bytes of the thread-local's index. -/
theorem idx_rd {q : BitVec 64} (h : InRange (addrOf workerIdTlsIndex) 16 q) : VRd x.E x.M q := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))

/-- The thread's number. -/
theorem Cx.Ok.numR : Rg x (x.tb + addrOf workerIdDtpoffLabel, 8) :=
  ⟨Nat.succ_pos _, hx.num.noWrap, fun i hi ↦ ⟨.inr (inRange_ofNat hi (by decide)), hx.num.word.1 i hi⟩⟩

end

/-! ## The accumulator's start -/

theorem qOf_ofQ {q : Nat → BitVec 64} {j : Nat} (hj : j < 6) : qOf (ofQ q) j = q j := by
  interval_cases j <;> simp only [qOf, ofQ, List.getD_cons_zero, List.getD_cons_succ, lane_pair_zero, lane_pair_one]

/-- A full accumulator holds the value from which the claim starts. -/
theorem slot_full [Kraken.Labels] {x : Cx} (hx : x.Ok) (hf : x.Full) : SlotIs x x.m0.dmem x.a0 := by
  have hm : ∀ o, o + 8 ≤ 56 → Mapped x.m0.dmem (x.sl + BitVec.ofNat 64 o) 8 := fun o ho i hi ↦ by
    rw [add_off]; exact hx.sl_map (inRange_ofNat (by omega) (by decide))
  refine ⟨⟨hm 0 (by decide), ?_⟩, fun j hj ↦ ⟨hm _ (by omega), ?_⟩⟩
  · rw [Cx.tag, ite_eq_left hf, slotTag, show x.sl + BitVec.ofNat 64 0 = x.sl from BitVec.add_zero _]
  · rw [Cx.a0, ite_eq_left hf, qOf_ofQ hj, slotQ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)]

/-- **The accumulator's bytes at the claim's end** are the claim's effect. -/
theorem slot_eff {x : Cx} [Kraken.Labels] (hx : x.Ok) {d : DataMem} (h : SlotIs x d (x.accT x.c.stop)) {q : BitVec 64} (hq : vW x.E x.M x.c q) :
    d.get? q = (vEffJ x.E x.M x.c x.m0.dmem).get? q := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange (show InRange x.sl 56 q from hq.2)
  have e : vEffJ x.E x.M x.c x.m0.dmem = slotWrite x.m0.dmem x.sl x.tag (x.accT x.c.stop) := by
    simp only [vEffJ, vEff, ite_eq_left hx.w]
    rfl
  rw [e, get?_slotWrite_in _ _ _ _ hi, slotBytes]
  split
  · next h8 =>
    have := WordAt.byte h.1 h8
    rwa [show x.sl + BitVec.ofNat 64 0 = x.sl from BitVec.add_zero _] at this
  · next h8 =>
    have := WordAt.byte (h.2 ((i - 8) / 8) (by omega)) (i := (i - 8) % 8) (Nat.mod_lt _ (by decide))
    rwa [add_off, show 8 + 8 * ((i - 8) / 8) + (i - 8) % 8 = i by omega] at this

section
variable [Host] {k : Nat} {x : Cx} {st : MachineState}

/-! ## The entry -/

/-- **From the entry to the call.** -/
theorem entry_go (hx : x.Ok) (hp : Placed code k) : Eventually x.tr (AtTls x k) ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  have hR := hx.envR
  have W := hx.win (d := x.m0.dmem) (fun q hq ↦ hq.elim hx.stk0 hx.sl_map) (fun _ _ ↦ rfl) (rds := [(x.E.env, 16)]) (by simpa using hR)
  let E := wenv x.m0 [(x.B, 88), (x.E.env, 16), (x.sl, 56)] [1] (Host.addrOf (k + 14)).toBitVec
  have esp : rspOf x.m0 = x.B + BitVec.ofInt 64 80 := by
    unfold Cx.B
    rw [show BitVec.ofInt 64 80 = BitVec.ofNat 64 80 by decide, BitVec.sub_add_cancel]
  have hm : Match E s0 x.m0 := match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨esp, hx.rdi.trans (ptr0 _).symm, trivial⟩ trivial trivial trivial
  have esi : (Sym.reg .rsi).eval E = BitVec.ofNat 64 x.c.start := by
    show reg x.m0 .rsi = _; rw [← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have edx : (Sym.reg .rdx).eval E = BitVec.ofNat 64 x.c.stop := by
    show reg x.m0 .rdx = _; rw [← hx.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e10 : (Sym.load 1 0 8).eval E = x.E.view := ldW (b := x.E.env) rfl (hx.inv.env 0 (by decide))
  refine W.walk tr_acc hp w0 (st := ⟨x.m0, Host.addrOf (k + 0)⟩) (ret := (Host.addrOf (k + 14)).toBitVec) rfl hm ⟨rfl, trivial⟩
    ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ?_, trivial⟩
  have hfr : ∀ i, 80 ≤ i → i < 88 → s.data.dmem.get? (x.B + BitVec.ofNat 64 i) = x.m0.dmem.get? (x.B + BitVec.ofNat 64 i) := fun i hi hi' ↦
    Win.byte W.wf h1 (lim := [(0, 0, 80)]) (by decide +kernel) fun p hp b n hg j _ h2 e ↦ by
      cases List.mem_singleton.1 hp
      cases hg
      have h2 : j < 80 := h2
      have e1 := hx.fr_at hi'
      rw [e, hx.fr_at (by omega)] at e1
      omega
  have hoff : ∀ q, ¬ scratchRet x.m0 x.S q → s.data.dmem.get? q = x.m0.dmem.get? q := fun q hq ↦
    Win.byte W.wf h1 (lim := [(0, 0, 80)]) (by decide +kernel) fun p hp b n hg j _ h2 e ↦ by
      cases List.mem_singleton.1 hp
      cases hg
      exact hq (e ▸ hx.fr_stk (by have h2 : j < 80 := h2; omega))
  refine
    { pc := h3.1, ret := h3.2, rsp := (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _), df := h1.df.trans hx.df
      mem := ⟨fun q hq ↦ h1.kept_ro W.wf q (hq.elim hx.stk0 hx.sl_map), fun q hq ↦ hoff q (hx.fix_off hq).1, fun i hi ↦ hfr _ (by omega) (by omega),
        fun p hp ↦ ?_⟩
      slot := fun q hq ↦ hoff q (hx.sl_stk hq)
      rdi := h1.regs .rdi (.label workerIdTlsIndex) (by decide +kernel)
      r14 := (h1.regs .r14 (.reg .rsi) (by decide +kernel)).trans esi
      r15 := (h1.regs .r15 (.ptr 1 0) (by decide +kernel)).trans (ptr0 _)
      rbx := (h1.regs .rbx (.load 1 0 8) (by decide +kernel)).trans e10 }
  have hr : ([(x.B, 88), (x.E.env, 16), (x.sl, 56)] : List (BitVec 64 × Nat))[0]? = some (x.B, 88) := rfl
  rw [List.append_nil] at hp
  simp only [Cx.base, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stored h1 hr (o := 16) (v := .reg .rdx) (by decide) (by decide +kernel) edx
  · exact stored h1 hr (o := 32) (v := .reg .rbx) (by decide) (by decide +kernel) rfl
  · exact stored h1 hr (o := 40) (v := .reg .r12) (by decide) (by decide +kernel) rfl
  · exact stored h1 hr (o := 48) (v := .reg .r13) (by decide) (by decide +kernel) rfl
  · exact stored h1 hr (o := 56) (v := .reg .r14) (by decide) (by decide +kernel) rfl
  · exact stored h1 hr (o := 64) (v := .reg .r15) (by decide) (by decide +kernel) rfl
  · exact stored h1 hr (o := 72) (v := .reg .rbp) (by decide) (by decide +kernel) rfl

/-- The call as `ClaimRunTls` asks for it. -/
theorem AtTls.at (hx : x.Ok) (h : AtTls x k st) : TlsAt x.rt x.S x.S' (VRd x.E x.M) x.m0 st where
  budget := hx.budget
  pc := h.pc
  stack := hx.stackOk h.rsp fun q hq ↦ h.mem.map q (.inl hq)
  sub q hq := (hx.low h.rsp hq).1
  idx q hq := idx_rd (h.rdi ▸ hq)
  mapped := by
    rw [h.rdi]
    intro i hi
    rw [h.mem.fix _ (.inl (idx_rd (inRange_ofNat hi (by decide))))]
    exact hx.inv.tls.1 i hi
  noWrap := by rw [h.rdi]; exact hx.inv.noWrap.2.2.2.2.2.2.2.1
  df := hx.rule h.rsp h.df

/-- **The call's return**, over any memory that has the claim's own bytes. -/
theorem AtTls.back (hx : x.Ok) (h : AtTls x k st) {st' : MachineState} {d' : DataMem}
    (hb : TlsBack x.S x.S' x.tb (VRd x.E x.M) (vW x.E x.M x.c) x.m0 st st')
    (hag : ∀ q, x.Rd q → d'.get? q = st'.data.dmem.get? q) : AtBack x k ⟨{ st'.data with dmem := d' }, st'.pc⟩ := by
  have own : ∀ q, x.Rd q → ¬ scratch st.data x.S' q → d'.get? q = st.data.dmem.get? q := fun q hq hn ↦ (hag q hq).trans (hb.mem q hq hn)
  have offs : ∀ q, ¬ scratchRet x.m0 x.S q → ¬ scratch st.data x.S' q := fun q hq hs ↦ hq (hx.low h.rsp (LibcWitness.scratch_scratchRet hs)).1
  have rfix : ∀ q, x.Fix q → x.Rd q := fun q hq ↦ hq.elim .inl fun h ↦ .inr (.inr (.inr h))
  have rsl : ∀ q, InRange x.sl 56 q → x.Rd q := fun q hq ↦ .inr (.inl ⟨hx.w, hq⟩)
  have rstk : ∀ q, scratchRet x.m0 x.S q → x.Rd q := fun q hq ↦ .inr (.inr (.inl hq))
  refine
    { pc := hb.pc.trans h.ret, rsp := hb.rsp.trans (by rw [h.rsp]), df := hb.df
      mem := h.mem.step (fun q hq hs ↦ ?_) (fun q hq ↦ own q (rfix q hq) (offs q (hx.fix_off hq).1)) (fun _ h ↦ h) fun i hi ↦ ?_
      slot := fun q hq ↦ (own q (rsl q hq) (offs q (hx.sl_stk hq))).trans (h.slot q hq)
      rax := ?_, r14 := (hb.regs .r14 rfl).trans h.r14, r15 := (hb.regs .r15 rfl).trans h.r15, rbx := (hb.regs .rbx rfl).trans h.rbx }
  · have hR : x.Rd q := hq.elim (rstk q) (rsl q)
    show (d'.get? q).isSome
    rw [hag q hR]
    exact hb.mapped q hR hs
  · have hi88 : i < 88 := by
      rcases hi with hi | ⟨p, hp, h1, h2⟩
      · exact hi.2
      · rw [List.append_nil] at hp
        simp only [Cx.base, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at h2; omega)
    exact own _ (rstk _ (hx.fr_stk hi88)) fun hs ↦ (hx.low h.rsp (LibcWitness.scratch_scratchRet hs)).2 hs i hi88 rfl
  · have hi : WordAt st.data.dmem (addrOf workerIdTlsIndex + 8#64) 8 0 := hx.inv.tls.2.of_agree fun i hi ↦ h.mem.fix _ (.inl (idx_rd (by
      rw [show addrOf workerIdTlsIndex + 8#64 + BitVec.ofNat 64 i = addrOf workerIdTlsIndex + BitVec.ofNat 64 (8 + i) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact inRange_ofNat (by omega) (by decide))))
    exact hb.rax.trans (by rw [h.rdi, hi.2]; exact BitVec.add_zero _)

/-! ## The first task -/

/-- **From the call's return to the first task's head.** The view has a part for each worker, so the bounds check passes. -/
theorem head_go (hx : x.Ok) (hp : Placed code k) (h : AtBack x k st) : Eventually x.tr (AtTask x k x.c.start) st := by
  have hlt := hx.lt
  obtain ⟨-, -, -, -, n5, n6⟩ := hx.nums hlt
  have hw := hx.w
  have hT : 128 * x.M.T ≤ 2 ^ 64 := by have := hx.slots_nw; unfold NoWrap at this; omega
  have r1 := hx.envR; have r2 := hx.viewR; have r3 := hx.numR; have r4 := hx.runR
  have r5 := hx.refR; have r6 := hx.foldR; have r7 := hx.chunkR
  have W := h.mem.win hx (rds := [(x.E.env, 16), (x.E.view, 24), (x.tb + addrOf workerIdDtpoffLabel, 8), (x.E.run, 24), (x.E.foldRef, 8), (x.E.fold, 32),
      (x.E.chunkP, 8)]) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7)
  let E := wenv st.data [(x.B, 88), (x.E.env, 16), (x.E.view, 24), (x.tb + addrOf workerIdDtpoffLabel, 8), (x.E.run, 24), (x.E.foldRef, 8), (x.E.fold, 32),
    (x.E.chunkP, 8), (x.sl, 56)] [1, 2, 3, 4, 5, 6, 7] (Host.addrOf (k + 149)).toBitVec
  have at0 : ∀ {d : DataMem} {a : BitVec 64} {v : Nat}, WordAt d a 8 v → WordAt d (a + BitVec.ofNat 64 0) 8 v := fun {d a v} h ↦ by
    rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  have L18 : (Sym.load 1 8 8).eval E = x.E.run := ldW (b := x.E.env) rfl (h.mem.rd r1 (by decide) (hx.inv.env 1 (by decide)))
  have L20 : (Sym.load 2 0 8).eval E = x.E.slots := ldW (b := x.E.view) rfl (h.mem.rd r2 (by decide) (hx.inv.view 0 (by decide)))
  have L28 : (Sym.load 2 8 8).eval E = BitVec.ofNat 64 1 := ldW (b := x.E.view) rfl (h.mem.rd r2 (by decide) (hx.inv.view 1 (by decide)))
  have L216 : (Sym.load 2 16 8).eval E = BitVec.ofNat 64 x.M.T := ldW (b := x.E.view) rfl (h.mem.rd r2 (by decide) (hx.inv.view 2 (by decide)))
  have L30 : (Sym.load 3 0 8).eval E = BitVec.ofNat 64 x.c.worker :=
    ld (b := x.tb + addrOf workerIdDtpoffLabel) rfl (h.mem.rd r3 (by decide) (at0 hx.num.word))
  have L416 : (Sym.load 4 16 8).eval E = x.E.foldRef := ldW (b := x.E.run) rfl (h.mem.rd r4 (by decide) hx.inv.run.1)
  have L50 : (Sym.load 5 0 8).eval E = x.E.fold := ldW (b := x.E.foldRef) rfl (h.mem.rd r5 (by decide) (at0 hx.inv.foldRef))
  have L60 : (Sym.load 6 0 8).eval E = x.E.chunkP := ldW (b := x.E.fold) rfl (h.mem.rd r6 (by decide) (hx.inv.fold 0 (by decide)))
  have L70 : (Sym.load 7 0 8).eval E = BitVec.ofNat 64 x.M.chunk := ld (b := x.E.chunkP) rfl (h.mem.rd r7 (by decide) (at0 hx.inv.chunk))
  have e14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 x.c.start := h.r14
  have e16 : (Sym.load 0 16 8).eval E = BitVec.ofNat 64 x.c.stop := h.mem.load (by simp [Cx.base])
  have eP : (Sym.bin .mul .W64 (.load 3 0 8) (.load 2 8 8)).eval E = BitVec.ofNat 64 x.c.worker := by rw [nv_mm L30 L28, Nat.mul_one]
  have eS : slotT.eval E = x.sl := by
    unfold slotT add64
    rw [ProverAsm.Bus.X64.Sort.ev_add, L20, nv_shl eP (by decide), show x.c.worker * 2 ^ 7 = 128 * x.c.worker by omega]
    rfl
  have al : (add64 (.reg .rax) (.label workerIdDtpoffLabel)).eval E = x.tb + addrOf workerIdDtpoffLabel + BitVec.ofInt 64 0 := by
    unfold add64
    rw [ProverAsm.Bus.X64.Sort.ev_add]
    show reg st.data .rax + addrOf workerIdDtpoffLabel = _
    rw [h.rax]
    exact (ptr0 _).symm
  have hm : Match E s14 st.data := match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨frame_known h.rsp, h.r15.trans (ptr0 _).symm, h.rbx.trans (ptr0 _).symm, trivial⟩ trivial trivial
    ⟨al, L18.trans (ptr0 _).symm, L416.trans (ptr0 _).symm, L50.trans (ptr0 _).symm, L60.trans (ptr0 _).symm, eS.trans (ptr0 _).symm,
      trivial⟩
  -- the bounds check's number of parts is one
  have cT : (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8))) (.load 2 8 8)).eval E = false :=
    (nv_lt (nv_sub L216 eP (by omega)) L28 (by omega) (by decide)).trans (decide_eq_false (by omega))
  have eM : (Sym.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8))) (.load 2 8 8))) (.load 2 8 8)
      (.bin .sub .W64 (.load 2 16 8) (.bin .mul .W64 (.load 3 0 8) (.load 2 8 8)))).eval E = BitVec.ofNat 64 1 := by
    rw [Sym.eval, SBool.eval, cT]
    exact L28
  have pos : ∀ {a : Sym}, a.eval E = BitVec.ofNat 64 1 → (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval E = false := fun {a} ha ↦ by
    simp [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, ha]
  have cW := pos eM
  have cL : (SBool.cmp .ult .W64 (.reg .r14) (.load 0 16 8)).eval E = true := (nv_lt e14 e16 (by omega) n6).trans (decide_eq_true hlt)
  have cN : (SBool.not (.cmp .ult .W64 (.reg .r14) (.load 0 16 8))).eval E = false := by rw [SBool.eval, cL]; rfl
  have hs : ∀ q, InRange x.sl 56 q → st.data.dmem.get? q = x.m0.dmem.get? q := h.slot
  have tg : (SBool.cmp .eq .W32 (.load 8 0 4) (.lit 1)).eval E = decide x.Full := by
    have e : E.load 8 0 4 = BitVec.ofNat 64 (wordOf x.m0.dmem x.sl 4) := by
      rw [load_eq_wordOf]
      show BitVec.ofNat 64 (wordOf st.data.dmem (x.sl + BitVec.ofNat 64 0) 4) = _
      rw [show x.sl + BitVec.ofNat 64 0 = x.sl from BitVec.add_zero _, wordOf_congr fun i hi ↦ hs _ (inRange_ofNat (by omega) (by decide))]
    have hb : wordOf x.m0.dmem x.sl 4 < 2 ^ 32 := wordOf_lt_pow _ _ 4
    show CmpOp.apply .eq .W32 (E.load 8 0 4) (BitVec.ofNat 64 1) = _
    rw [e]
    have el : ∀ {z : Nat}, z < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 z)).toNat = z := fun hz ↦ by
      simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    refine (beq_eq_decide _ _).trans (decide_eq_decide.2 ⟨fun h' ↦ ?_, fun h' ↦ by rw [show wordOf x.m0.dmem x.sl 4 = 1 from h']⟩)
    show wordOf x.m0.dmem x.sl 4 = 1
    rw [← el hb, h', el (by decide)]
  have c8 : (Sym.bin .mul .W64 (.load 7 0 8) (.lit 8)).eval E = BitVec.ofNat 64 (x.M.chunk * 8) := nv_mul L70 8
  have c24 : (Sym.bin .add .W64 (.bin .mul .W64 (.load 7 0 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.load 7 0 8) (.lit 8)) (.lit 2))).eval E =
      BitVec.ofNat 64 (24 * x.M.chunk) := (nv_add c8 (nv_mul c8 2)).trans (by congr 1; omega)
  have e8 : (Sym.bin .add .W64 slotT (.lit 8)).eval E = x.sl + 8#64 := by rw [ProverAsm.Bus.X64.Sort.ev_add, eS]; rfl
  have hr0 : ([(x.B, 88), (x.E.env, 16), (x.E.view, 24), (x.tb + addrOf workerIdDtpoffLabel, 8), (x.E.run, 24), (x.E.foldRef, 8), (x.E.fold, 32),
    (x.E.chunkP, 8), (x.sl, 56)] : List (BitVec 64 × Nat))[0]? = some (x.B, 88) := rfl
  have hr8 : ([(x.B, 88), (x.E.env, 16), (x.E.view, 24), (x.tb + addrOf workerIdDtpoffLabel, 8), (x.E.run, 24), (x.E.foldRef, 8), (x.E.fold, 32),
    (x.E.chunkP, 8), (x.sl, 56)] : List (BitVec 64 × Nat))[8]? = some (x.sl, 56) := rfl
  -- what the two leaves at a task's head share
  have mk : ∀ {S : SState} {s : MachineState} {lim : List (Nat × Nat × Nat)}, Match E S s.data → writesWithin S lim = true →
      avoid 8 lim (x.base ++ []) = true → (∀ i < 8, findWrite 0 (8 + i) S.mem = some (.bin .add .W64 slotT (.lit 8), i)) →
      (∀ i < 8, findWrite 0 (24 + i) S.mem = some (.bin .add .W64 (.bin .mul .W64 (.load 7 0 8) (.lit 8))
        (.bin .mul .W64 (.bin .mul .W64 (.load 7 0 8) (.lit 8)) (.lit 2)), i)) → Me x (lB x) s.data.dmem := fun {S s lim} h1 hl ha f1 f2 ↦
    ((h.mem.walk hx (l' := []) W.wf h1 hl (fun _ h ↦ h) ha).cons (stored h1 hr0 (by decide) f2 c24)).cons (stored h1 hr0 (by decide) f1 e8)
  refine W.walk tr_acc hp w14 (ret := (Host.addrOf (k + 149)).toBitVec) h.pc hm ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, fun s ⟨h1, c1, h3⟩ ↦ .done _ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · exact absurd (cW.symm.trans c1.1) (by decide)
  · exact absurd (cN.symm.trans c1.1) (by decide)
  · have hnf : ¬ x.Full := of_decide_eq_true ((nv_not tg).symm.trans c1.2.1)
    have ea : x.accT x.c.start = uzero := by rw [accT_start, Cx.a0, ite_eq_right hnf]
    have hz : ∀ j < 6, ∀ i < 8, findWrite 8 (8 + 8 * j + i) w14.S2.mem = some (.lit 0, i) := by decide +kernel
    exact
      { pc := h3, rsp := h1.regs .rsp (.ptr 0 8) (by decide +kernel), df := h1.df.trans h.df
        mem := mk h1 (lim := [(0, 8, 16), (0, 24, 32), (8, 0, 56)]) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
        slot := by
          rw [ea]
          refine ⟨?_, fun j hj ↦ stored h1 hr8 (v := .lit 0) (by omega) (hz j hj) (qOf_uzero j).symm⟩
          have := stored h1 hr8 (o := 0) (v := .lit 1) (a := 1#64) (by decide) (by decide +kernel) rfl
          rw [Cx.tag, ite_eq_right hnf]
          exact this
        rcx := (h1.regs .rcx slotT (by decide +kernel)).trans eS, r8 := (h1.regs .r8 (.load 5 0 8) (by decide +kernel)).trans L50
        rdx := (h1.regs .rdx (.load 7 0 8) (by decide +kernel)).trans L70
        r10 := (h1.regs .r10 (.lit 0) (by decide +kernel)).trans (by rw [ea, qOf_uzero]; rfl)
        v := fun j hj ↦ (h1.vregs .mm0 [.lit 0, .lit 0, .lit 0, .lit 0] (by decide +kernel) j (hv j hj)).trans (by
          rw [ea, qOf_uzero]; interval_cases j <;> rfl)
        i1 := Nat.le_refl _, i2 := hlt
        r14 := (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans e14
        r11 := (h1.regs .r11 _ (by decide +kernel)).trans (nv_mm c24 e14) }
  · have hf : x.Full := Classical.not_not.1 (of_decide_eq_false ((nv_not tg).symm.trans c1.2.1))
    have hs0 : SlotIs x st.data.dmem (x.accT x.c.start) := by rw [accT_start]; exact (slot_full hx hf).agree hs
    have hl : writesWithin w14.S3 [(0, 8, 16), (0, 24, 32)] = true := by decide +kernel
    have q : ∀ j < 6, E.load 8 (8 + 8 * j) 8 = qOf (x.accT x.c.start) j := fun j hj ↦ ldW (b := x.sl) rfl (hs0.2 j hj)
    exact
      { pc := h3, rsp := h1.regs .rsp (.ptr 0 8) (by decide +kernel), df := h1.df.trans h.df
        mem := mk h1 hl rfl (by decide +kernel) (by decide +kernel)
        slot := hs0.agree fun q hq ↦ slot_kept hx W.wf h1 hl rfl hq
        rcx := (h1.regs .rcx slotT (by decide +kernel)).trans eS, r8 := (h1.regs .r8 (.load 5 0 8) (by decide +kernel)).trans L50
        rdx := (h1.regs .rdx (.load 7 0 8) (by decide +kernel)).trans L70
        r10 := (h1.regs .r10 (.load 8 16 8) (by decide +kernel)).trans (q 1 (by decide))
        v := fun j hj ↦ (h1.vregs .mm0 [.load 8 24 8, .load 8 32 8, .load 8 40 8, .load 8 48 8] (by decide +kernel) j (hv j hj)).trans (by
          have := q (j + 2) (by omega)
          interval_cases j <;> exact this)
        i1 := Nat.le_refl _, i2 := hlt
        r14 := (h1.regs .r14 (.reg .r14) (by decide +kernel)).trans e14
        r11 := (h1.regs .r11 _ (by decide +kernel)).trans (nv_mm c24 e14) }
  · exact absurd (cL.symm.trans c1.1) (by decide)

/-! ## The return -/

/-- **The return.** -/
theorem exit_go (hx : x.Ok) (hp : Placed code k) (h : AtExit x k (x.accT x.c.stop) st) :
    Eventually x.tr (ClaimEnd (vEffJ x.E x.M) (vW x.E x.M) x.c x.m0) st := by
  have W := h.mem.win hx (rds := []) (by simp)
  let E := wenv st.data [(x.B, 88), (x.sl, 56)] [] 0
  have hm0 : Match E b56 st.data := match_ofMachine_ro (ro := []) ⟨rfl, rfl, trivial⟩ ⟨frame_known h.rsp, trivial⟩ trivial trivial trivial
  have hm : Match E s56 st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  refine W.walk tr_acc hp w125 (ret := 0) h.pc hm ⟨trivial, trivial⟩ ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ⟨?_, ?_, fun g hg ↦ ?_, h1.df.trans h.df, fun q hq ↦
    slot_eff hx (h.slot.agree fun q hq ↦ slot_kept hx W.wf h1 (lim := []) (by decide +kernel) rfl hq) hq⟩, trivial⟩
  · refine h3.trans ?_
    have eB : x.B + BitVec.ofNat 64 80 = rspOf x.m0 := BitVec.sub_add_cancel _ _
    have hm0 : Mapped x.m0.dmem (rspOf x.m0) 8 := fun i hi ↦ by rw [← eB, add_off]; exact hx.stk0 (hx.fr_stk (by omega))
    have hw : WordAt x.m0.dmem (rspOf x.m0) 8 (word x.m0.dmem (rspOf x.m0)).toNat := LibcWitness.wordAt_of_byteOf fun i hi ↦ by
      rw [List.getElem_map, List.getElem_range]; exact Sym.get?_of_word hm0 (by simpa using hi)
    show Int64.ofBitVec (E.load 0 80 8) = _
    rw [ldW (env := E) (b := x.B) (v := word x.m0.dmem (rspOf x.m0)) rfl (by
      show WordAt st.data.dmem _ 8 _
      rw [eB]
      exact hw.of_agree fun i hi ↦ by rw [← eB, add_off]; exact h.mem.ret i hi)]
    rfl
  · have e : (Sym.ptr 0 88).eval E = rspOf x.m0 - BitVec.ofNat 64 80 + (BitVec.ofNat 64 80 + 8#64) := rfl
    exact (h1.regs .rsp (.ptr 0 88) (by decide +kernel)).trans (e.trans (by rw [← BitVec.add_assoc, BitVec.sub_add_cancel]))
  · have key : ∀ p ∈ ([(32, .rbx), (40, .r12), (48, .r13), (56, .r14), (64, .r15), (72, .rbp)] : List (Nat × Reg64)), s.data.regs.get64 p.2 = x.m0.regs.get64 p.2 := by
      intro p hp'
      have : w125.S0.reg p.2 = some (.load 0 p.1 8) := by revert p; decide +kernel
      refine (h1.regs p.2 _ this).trans (h.mem.load (v := reg x.m0 p.2) ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Cx.base]
    have : ∃ p ∈ ([(32, .rbx), (40, .r12), (48, .r13), (56, .r14), (64, .r15), (72, .rbp)] : List (Nat × Reg64)), p.2 = g := by
      cases g <;> revert hg <;> decide
    obtain ⟨p, h1, rfl⟩ := this
    exact key p h1

/-! ## The claim -/

/-- **The claim closure's contract**: on every environment and model whose bytes are off the threads' numbers, with the runtime's budget below its `80`
bytes of stack, a claim calls `__tls_get_addr` once and returns with its effect `vEffJ`. It does not stop: `Stp` is any set. -/
theorem value_run (hp : Placed code k) {rt : Runtime} {S : Nat} (hS : rt.budget + 80 ≤ S) (E : VEnv) (M : VModel) (tbs : Nat → BitVec 64) (cell : BitVec 64)
    (Stp : MachineState → Prop) :
    ClaimRunTls rt S M.T tbs (vJob E M) cell (VInv 0 E M) (VJ E M) (vEffJ E M) (vW E M) (vR E M) (fun _ ↦ 1) Stp := by
  intro c hc m hm _ hn
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, hinv, -, hdf⟩ := hm
  obtain ⟨hc1, hc2, hc3⟩ := hc
  let x : Cx := ⟨E, M, rt, S, S - 80, m, tbs c.worker, c⟩
  have hx : x.Ok :=
    { lt := hc1, le := hc2, w := hc3, rdi := hrdi, rsi := hrsi, rdx := hrdx, stack := hst, room := (by show S - 80 + 80 ≤ S; omega)
      budget := (by show rt.budget ≤ S - 80; omega), align := hal, df := hdf, inv := hinv, off := hJ, num := hn }
  have he : (vJob E M).entry = Host.addrOf (k + 0) := hp.label rfl
  rw [he]
  show TlsGo _ _ _ _ _ _ _ _ _ 1 _
  rw [TlsGo]
  refine (run_kept (entry_go hx hp)).monoR fun st1 ⟨h1, hs1, hk1⟩ ↦ .inr ⟨⟨hs1, hk1⟩, S - 80, h1.at hx, fun st' d' hb hag _ ↦ ?_⟩
  rw [TlsGo]
  refine (run_kept (Eventually.bindR (head_go hx hp (h1.back hx hb hag)) fun s h2 ↦ Eventually.bindR (tasks_go hx hp _ _ s (Nat.le_refl _) h2) fun _ ↦
    exit_go hx hp)).monoR fun st2 ⟨h2, hs2, hk2⟩ ↦ .inr ⟨⟨hs2, hk2⟩, h2⟩

omit [Host] in
/-- **The claims fold into the accumulators**: these are apart from each other and from what the claims read. -/
theorem value_folds [Kraken.Labels] {E : VEnv} {M : VModel} {d0 : DataMem} (hI : VInv 0 E M d0) {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ VJ E M (cell + BitVec.ofNat 64 i)) : Folds M.T M.tasks cell (VInv 0 E M) (VJ E M) (vEffJ E M)
      (fun w p ↦ w < M.T ∧ SlotByte (slotA E.slots w) p) (vR E M) := by
  have hnw : NoWrap E.slots (128 * M.T) := hI.noWrap.2.2.2.2.2.2.2.2.2.2
  refine ⟨vConfined hnw hcell, fun w w' q h h' ↦ Classical.byContradiction fun hne ↦ slot_apart hnw h.1 h'.1 hne h.2 h'.2,
    fun _ _ q _ h h' ↦ hI.slotsApart q (slotByte_inRange hnw h'.1 h'.2) h, fun w hw q h ↦ .inr (slotByte_inRange hnw hw h.2),
    fun c d h ↦ vInvFrame 0 E M d _ h (vEff_kept E M c d) fun q hq ↦ vEff_writes E M c d q fun h ↦ hq ⟨c, h⟩,
    fun d0 h0 c d _ hag hm ↦ h0.of_rd (fun q hq ↦ hag q (.inl hq)) fun i hi ↦ hm _ (.inr (inRange_ofNat hi (by unfold NoWrap at hnw; omega)))⟩

#guard_axioms value_run
#guard_axioms value_folds

end

end

end ProverX64V3Clmul.KeccakGkr.Value
