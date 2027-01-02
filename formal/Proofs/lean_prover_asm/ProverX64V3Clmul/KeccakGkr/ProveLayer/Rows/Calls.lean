module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ObjWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldCalls
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Alloc
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Words
import ProverAsm.Heavy

/-!
# Calls on the way to a stop (x86-64)

`addG`, `duplexG`, `muAtG`, `eqTableG`, `memsetG`, `memcpyG`: a call from a callee's entry (`AtCall`) to the place after it, as `ToRound`'s `mallocG`: what it keeps is `Eff`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec duplexSym addScalarStack)
open ProverAsm.Statement.Transcript (observed sampled)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Field.Powers (powersFrame)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor Area)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode addScalarSym)
open Layer.MuAt (muAtLabel muFrame)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ToRound ToSkip

set_option Elab.async false

public section

variable [Host] {k S' : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {i ic : Nat} {st s0 : MachineState} {M : MachineState → Prop}

/-- A block of the run is off the transcript. -/
theorem blk_ps (he : LEntry c) (R : LRun c lines bl sp pf pv σ st.data) {b : Region} (hb : b ∈ bl) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    KeepBut c σ st.data.dmem (InRegions (pv.block 1)) (InRange c.ps psSize) q :=
  have hp := (R.block_off he hb hq).2.1
  ⟨R.blk_keep he hb hq, fun ⟨b', hb', hq'⟩ ↦ hp (.inr ⟨b', List.mem_append_left _ (List.mem_append_left _ hb'), hq'⟩), fun hq' ↦ hp (.inl hq')⟩

/-- **A call of `add_scalar`** on the element at the frame's offset `o`. -/
theorem addG (hadd : AddScalarAt c.rt S') (hSi : Fits c (addScalarStack S')) (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ addScalarSym i st) (hc : (ic, some addScalarSym) ∈ callsIn layerCode 0 layerCode.length)
    (hdi : reg st.data .rdi = c.ps) {o : Nat} (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 24 ≤ 74480) {y : E} (hy : ElemAt st.data.dmem (c.l + BitVec.ofNat 64 o) y) (hgr : sp.ground = none)
    (hlen : pf.length < 2 ^ 61)
    (ok : ∀ st' σ' pv', AtL k c lines bl (observed sp y) (pf ++ y.toBytes) pv' σ' i st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, b ∈ bl) → Eff c K [(0, 16)] st.data.dmem st'.data.dmem) → Goes k s0 M st') :
    Goes k s0 M st := by
  refine Goes.cpsStop (Stp := AllocAbort) (P := fun st2 ↦ ∃ σ2 pv2, st2.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) ∧
      LRun c lines bl (observed sp y) (pf ++ y.toBytes) pv2 σ2 st2.data ∧ LSt c.dc 16 (KeepBut c σ st.data.dmem (InRegions (pv.block 1)) (InRange c.ps psSize)) [(0, 16)] st.data σ2 st2.data)
    (fun R hab cont ↦ LRun.addScalar hadd hSi he h.run h.rsp h.df h.pc hdi hsi ho ho' (elemAt_bytes.mp hy) hgr hlen hab fun st2 σ2 pv2 a1 a2 a3 a4 ↦ cont st2 ⟨σ2, pv2, a1, a2, a3, a4⟩)
    (fun s hs hr1 hr2 ↦ Rows.refused_sub hc (by decide +kernel) hr1 h.pc hs hr2) ?_
  rintro st2 ⟨σ2, pv2, h1, h2, R, L⟩
  exact ok st2 σ2 pv2 (h.back he h1 h2 L (fun _ hq ↦ ps_stk he h.run hq) R) h2 fun K hK ↦ L.eff fun b hb q hq ↦ blk_ps he h.run (hK b hb) hq

/-- **A call of `duplex`**, its challenge at the frame's offset `o`. -/
theorem duplexG (hdup : DuplexSpec) (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ duplexSym i st) {o : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = c.ps) (ho : 16 ≤ o) (ho' : o + 24 ≤ 74480)
    (hgr : sp.ground = none)
    (ok : ∀ st', AtL k c lines bl (sampled sp).2 pf pv σ i st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, b ∈ bl) → Eff c K [(0, 16), (o, o + 24)] st.data.dmem st'.data.dmem) →
      ElemAt st'.data.dmem (c.l + BitVec.ofNat 64 o) (sampled sp).1 → Goes k s0 M st') : Goes k s0 M st := by
  refine Goes.cps (P := fun st2 ↦ st2.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) ∧ LRun c lines bl (sampled sp).2 pf pv σ st2.data ∧
      LSt c.dc 16 (KeepBut c σ st.data.dmem (InRegions (pv.block 1)) (InRange c.ps psSize)) [(0, 16), (o, o + 24)] st.data σ st2.data ∧ BytesAt st2.data.dmem (c.l + BitVec.ofNat 64 o) (sampled sp).1.toBytes)
    (fun R cont ↦ LRun.duplex hdup he h.run h.rsp h.df h.pc hdi hsi ho ho' hgr fun st2 a1 a2 a3 a4 a5 ↦ cont st2 ⟨a1, a2, a3, a4, a5⟩) ?_
  rintro st2 ⟨h1, h2, R, L, hb⟩
  exact ok st2 (h.back he h1 h2 L (fun _ hq ↦ ps_stk he h.run hq) R) h2 (fun K hK ↦ L.eff fun b hb q hq ↦ blk_ps he h.run (hK b hb) hq) (elemAt_bytes.mpr hb)

/-- **A call of `mu_at`** on the element at the frame's offset `p`, its 16 weights at `o`. -/
theorem muAtG (hmu : MuAtAt c.rt S') (hSi : Fits c (S' + muFrame + powersFrame)) (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ muAtLabel i st) (hc : (ic, some muAtLabel) ∈ callsIn layerCode 0 layerCode.length)
    {o p : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 p) (ho : 16 ≤ o ∧ o + 384 ≤ 74480) (hp : 16 ≤ p ∧ p + 24 ≤ 74480) (hop : o + 384 ≤ p ∨ p + 24 ≤ o) {x : E}
    (hx : ElemAt st.data.dmem (c.l + BitVec.ofNat 64 p) x)
    (ok : ∀ st' σ', AtL k c lines bl sp pf pv σ' i st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K [(0, 16), (o, o + 384)] st.data.dmem st'.data.dmem) →
      (ElemsAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 16 fun i ↦ (keccakInstanceWeights x).getD i 0) → Goes k s0 M st') : Goes k s0 M st := by
  refine Goes.cpsStop (Stp := AllocAbort) (P := fun st2 ↦ ∃ σ2, st2.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) ∧ LRun c lines bl sp pf pv σ2 st2.data ∧
      LSt c.dc 16 (KeepBut c σ st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16), (o, o + 384)] st.data σ2 st2.data ∧ ElemsAt st2.data.dmem (c.l + BitVec.ofNat 64 o) 16 fun i ↦ (keccakInstanceWeights x).getD i 0)
    (fun R hab cont ↦ h.run.muAt hmu hSi he h.rsp h.df h.pc hdi hsi ho hp hop hx hab fun st2 σ2 a1 a2 a3 a4 a5 ↦ cont st2 ⟨σ2, a1, a2, a3, a4, a5⟩)
    (fun s hs hr1 hr2 ↦ Rows.refused_sub hc (by decide +kernel) hr1 h.pc hs hr2) ?_
  rintro st2 ⟨σ2, h1, h2, R, L, hb⟩
  exact ok st2 σ2 (h.back he h1 h2 L (fun _ hq ↦ (hq.elim id id).elim) R) h2 (fun K hK ↦ L.eff fun b hb q hq ↦ keepBut0 ((hK b hb).keep he h.run hq)) hb

/-- **A call of `eq_table`** on the slice `xs` at `a`, its `Vec` at the frame's offset `o`. -/
theorem eqTableG {Sc : Nat} (heq : EqTableAbort c.rt Sc c.X) (hSc : 160 ≤ Sc) (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ Field.MultilinearEqTable.entryLabel i st)
    (hc : (ic, some Field.MultilinearEqTable.entryLabel) ∈ callsIn layerCode 0 layerCode.length) {xs : List E} (hlen : xs.length < 59) (hS : Fits c (frameSize + stackFor xs.length Sc)) {o : Nat}
    (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 24 ≤ 74480) {a : BitVec 64} (hsi : reg st.data .rsi = a) (hdx : reg st.data .rdx = BitVec.ofNat 64 xs.length)
    (hA : Area (frameSize + stackFor xs.length Sc) σ c.X lines st.data a (24 * xs.length)) (hap : Apart (c.l + BitVec.ofNat 64 o) 24 a (24 * xs.length) ∨ xs.length = 0) (hat : ProverX64V3Clmul.Mle.EqEval.EsAt st.data.dmem a xs)
    (ok : ∀ st' σ' lines' buf, AtL k c lines' ((buf, 24 * 2 ^ xs.length) :: bl) sp pf pv σ' i st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ K, (∀ b ∈ K, b ∈ bl) → Eff c K [(0, 16), (o, o + 24)] st.data.dmem st'.data.dmem) →
      WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 (2 ^ xs.length) → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 8)) 8 buf.toNat → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 (2 ^ xs.length) →
      (∀ x < 2 ^ xs.length, ProverX64V3Clmul.Mle.EqEval.EAt st'.data.dmem (buf + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight xs x)) → Goes k s0 M st') : Goes k s0 M st := by
  refine Goes.cpsStop (Stp := AllocAbort) (P := fun st2 ↦ ∃ σ2 lines' buf, st2.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) ∧ LRun c lines' ((buf, 24 * 2 ^ xs.length) :: bl) sp pf pv σ2 st2.data ∧
      LSt c.dc 16 (KeepBut c σ st.data.dmem (LineB c lines) fun q ↦ c.X.W lines st.data.dmem q ∨ False) [(0, 16), (o, o + 24)] st.data σ2 st2.data ∧
      WordAt st2.data.dmem (c.l + BitVec.ofNat 64 o) 8 (2 ^ xs.length) ∧ WordAt st2.data.dmem (c.l + BitVec.ofNat 64 (o + 8)) 8 buf.toNat ∧ WordAt st2.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 (2 ^ xs.length) ∧
      ∀ x < 2 ^ xs.length, ProverX64V3Clmul.Mle.EqEval.EAt st2.data.dmem (buf + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight xs x))
    (fun R hab cont ↦ h.run.eqTable heq hSc he h.rsp h.df h.pc hlen hS hdi ho ho' hsi hdx hA hap hat hab fun st2 σ2 l2 b2 a1 a2 a3 a4 a5 a6 a7 a8 _ _ ↦ cont st2 ⟨σ2, l2, b2, a1, a2, a3, a4, a5, a6, a7, a8⟩)
    (fun s hs hr1 hr2 ↦ Rows.refused_sub hc (by decide +kernel) hr1 h.pc hs hr2) ?_
  rintro st2 ⟨σ2, l2, b2, h1, h2, R, L, w1, w2, w3, hb⟩
  have hsh : ∀ q, LineB c lines q ∨ (c.X.W lines st.data.dmem q ∨ False) → c.X.Shared lines st.data.dmem q := fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inr hq))) fun hq ↦ .inl (hq.resolve_right id)
  exact ok st2 σ2 l2 b2 (h.back he h1 h2 L (fun q hq hs ↦ h.run.stackX q (.inl hs) (hsh q hq)) R) h2
    (fun K hK ↦ L.eff fun b hb q hq ↦ ⟨h.run.blk_keep he (hK b hb) hq, fun h' ↦ (h.run.blOff b (hK b hb) q hq).1 (hsh q (.inl h')), fun h' ↦ (h.run.blOff b (hK b hb) q hq).1 (hsh q (.inr h'))⟩) w1 w2 w3 hb

/-- **A call of `memset`** of `n` zero bytes in the frame, from its offset `o`. -/
theorem memsetG (hms : MemsetSpec c.rt S') (hSi : Fits c S') (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ "memset" i st) {o n : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = 0)
    (hn : (reg st.data .rdx).toNat = n) (hpos : 0 < n) (ho : 16 ≤ o) (ho' : o + n ≤ 74480)
    (ok : ∀ st', AtL k c lines bl sp pf pv σ i st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K [(0, 16), (o, o + n)] st.data.dmem st'.data.dmem) →
      (∀ j < n, st'.data.dmem.get? (c.l + BitVec.ofNat 64 (o + j)) = some 0) → Goes k s0 M st') : Goes k s0 M st := by
  have hfr : ∀ q, InRange (c.l + BitVec.ofNat 64 o) n q → InRange c.l 74480 q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (by omega)
  have hnw : NoWrap (c.l + BitVec.ofNat 64 o) n := by
    have h1 : c.l.toNat + 74480 ≤ 2 ^ 64 := he.frameOk.1.frame_nw
    show (c.l + BitVec.ofNat 64 o).toNat + n ≤ _
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have hoff : ∀ q, InRange (c.l + BitVec.ofNat 64 o) n q → ¬scratchRet c.m0 c.N q ∨ InRange c.l 74480 q := fun q hq ↦ .inr (hfr q hq)
  refine Goes.cps (P := fun st2 ↦ st2.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) ∧ LRun c lines bl sp pf pv σ st2.data ∧
      LSt c.dc 16 (KeepBut c σ st.data.dmem (fun _ ↦ False) (InRange (c.l + BitVec.ofNat 64 o) n)) [(0, 16), (o, o + n)] st.data σ st2.data ∧ BytesAt st2.data.dmem (c.l + BitVec.ofNat 64 o) (List.replicate n (UInt8.ofNat (reg st.data .rsi).toNat)))
    (fun R cont ↦ h.run.memset hms hSi he h.rsp h.df h.pc hdi hn hpos hnw (fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + j, by omega, by omega, Nat.le_add_right .., Nat.add_lt_add_left hj _, Prove.add_add_ofNat _ _ _⟩) (List.mem_cons_self ..)
      fun st2 a1 a2 a3 a4 a5 ↦ cont st2 ⟨a1, a2, a3, a4, a5⟩) ?_
  rintro st2 ⟨h1, h2, R, L, hb⟩
  refine ok st2 ⟨⟨L.rsp, (h2 .rbp rfl).trans h.rbp, L.df, saved_keep' he h.run h.saved L fun q hq ↦ hoff q (hq.resolve_left id), R⟩, h1.trans h.ret⟩ h2
    (fun K hK ↦ L.eff fun b hb q hq ↦ have kq := (hK b hb).keep he h.run hq
      ⟨kq, id, fun hq' ↦ kq.2.2 (he.frameOk.1.frame_stk (hfr q hq'))⟩) fun j hj ↦ ?_
  have := hb j (by simpa using hj)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_replicate, hsi] at this
  exact this

/-- **A call of `memcpy`** of `n` bytes of the frame, from its offset `o`, to an object of the caller's, at its byte `t`. -/
theorem memcpyG (hmc : MemcpySpec c.rt S') (hSi : Fits c S') (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ "memcpy" i st) {b : Region} {t o n : Nat} (hb : b = (c.out, 456)) (hdi : reg st.data .rdi = b.1 + BitVec.ofNat 64 t)
    (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 o) (hn : (reg st.data .rdx).toNat = n) (hpos : 0 < n) (ho : 16 ≤ o) (ho' : o + n ≤ 74480) (ht : t + n ≤ b.2)
    (ok : ∀ st', AtL k c lines bl sp pf pv σ i st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ K, (∀ b' ∈ K, KeptB c bl b' ∧ b ≠ b') → Eff c K [(0, 16)] st.data.dmem st'.data.dmem) →
      (∀ q, InRange b.1 b.2 q → ¬InRange (b.1 + BitVec.ofNat 64 t) n q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ j < n, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 (t + j)) = st.data.dmem.get? (c.l + BitVec.ofNat 64 (o + j))) → Goes k s0 M st') : Goes k s0 M st := by
  have hbk : KeptB c bl b := .inr (by rw [hb]; exact List.mem_cons_self ..)
  have hin : ∀ q, InRange (b.1 + BitVec.ofNat 64 t) n q → InRange b.1 b.2 q := fun q hq ↦ sub_in ht hq
  have R1 := hbk.sub he h.run h.rsp h.df hpos ht
  have hO : ∀ q, InRange b.1 b.2 q → Ours c bl q := fun q hq ↦ .inl (.inl (by rw [hb] at hq; exact hq))
  have hM : ∀ j < n, (st.data.dmem.get? (c.l + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome := fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.run.stackMapped he (he.stk_ret (he.frameOk.1.frame_stack (show o + j < 74480 by omega)))
  have hnw : NoWrap (c.l + BitVec.ofNat 64 o) n := by
    have h1 : c.l.toNat + 74480 ≤ 2 ^ 64 := he.frameOk.1.frame_nw
    show (c.l + BitVec.ofNat 64 o).toNat + n ≤ _
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  refine Goes.cps (P := fun st2 ↦ st2.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) ∧ LRun c lines bl sp pf pv σ st2.data ∧
      LSt c.dc 16 (KeepBut c σ st.data.dmem (fun _ ↦ False) (InRange (b.1 + BitVec.ofNat 64 t) n)) [(0, 16)] st.data σ st2.data ∧ BytesAt st2.data.dmem (b.1 + BitVec.ofNat 64 t) (bytesOf st.data.dmem (c.l + BitVec.ofNat 64 o) n))
    (fun R cont ↦ h.run.memcpy hmc hSi he h.rsp h.df h.pc hdi hsi hn hpos R1.2.2.1 hM hnw (apartB (a := (_, n)) (b := (_, n)) R1.2.2.1 hnw hpos hpos fun q hq hq' ↦ by
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq'
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
        exact ours_stk he h.run (hO _ (hin _ hq)) (he.stk_ret (he.frameOk.1.frame_stack (show o + j < 74480 by omega))))
      (fun q hq ↦ .inr (hO q (hin q hq))) (List.mem_cons_self ..) fun st2 a1 a2 a3 a4 a5 ↦ cont st2 ⟨a1, a2, a3, a4, a5⟩) ?_
  rintro st2 ⟨h1, h2, R, L, hbs⟩
  refine ok st2 (h.back he h1 h2 L (fun q hq ↦ ours_stk he h.run (hO q (hin q (hq.resolve_left id)))) R) h2
    (fun K hK ↦ L.eff fun b' hb' q hq ↦ ⟨(hK b' hb').1.keep he h.run hq, id, fun hq' ↦ (hK b' hb').1.apart he h.run hbk (Ne.symm (hK b' hb').2) hq (hin q hq')⟩)
    (fun q hq hn' ↦ (L.keep q ⟨hbk.keep he h.run hq, id, hn'⟩).1) fun j hj ↦ ?_
  have hl : (bytesOf st.data.dmem (c.l + BitVec.ofNat 64 o) n).length = n := by simp [NativeRustcX64.bytesOf]
  have := hbs j (by rw [hl]; exact hj)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [this]
  have hm := hM j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hm
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
  rw [hv]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, BitVec.add_assoc, ← BitVec.ofNat_add, hv, Option.getD_some]

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.memcpyG
