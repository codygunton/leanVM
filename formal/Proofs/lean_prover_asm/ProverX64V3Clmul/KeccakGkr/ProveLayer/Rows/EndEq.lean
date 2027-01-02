module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndValue
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndModel
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Coefs
import ProverX64V3Clmul.Mle.C1.Square
import ProverAsm.Mle.Eq
import ProverAsm.Heavy

/-!
# The claim that `prove_layer` leaves: the instance weights, the equality weights (x86-64)

`to_chi`: from the call of `mu_at` (9484) to the loop of `chi_weights` (9592), where the state is `ChAt`, or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.Field.Powers (powersFrame)
open Layer.MuAt (muFrame)
open ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round hiding toF_add toF_toE
open ToRound ToSkip

set_option Elab.async false

@[expose] public section

/-- The two low words of a vector register. -/
def L2 (m : MachineData) (r : RegMm) (a b : BitVec 64) : Prop := lane64 (m.zmms.get512 r) 0 = a ∧ lane64 (m.zmms.get512 r) 1 = b

/-- An element in three registers, as the products by it take it. -/
structure Kar3 (m : MachineData) (r0 r1 r2 : RegMm) (x : E) : Prop where
  lo : L2 m r0 (toF x).c0 (toF x).c1
  mid : L2 m r1 (toF x).c2 ((toF x).c0 ^^^ (toF x).c1)
  cross : L2 m r2 ((toF x).c0 ^^^ (toF x).c2) ((toF x).c1 ^^^ (toF x).c2)

/-- **The frame's words that the end has made for the result**: the point's three, the two buffers to free, the value's last limb, the instance weights. -/
structure Kw (c : LCall) (P : Ptrs3) (Q Eb : BitVec 64) (s y : E) (np nr : Nat) (m : MachineData) : Prop where
  np : FW c.m0 m 96 np
  pt : FW c.m0 m 480 P.point.toNat
  nr : FW c.m0 m 704 nr
  q : FW c.m0 m 608 Q.toNat
  eb : FW c.m0 m 32 Eb.toNat
  cap : FW c.m0 m 2432 2048
  y2 : FW c.m0 m 192 (toF y).c2.toNat
  mu : ElemsAt m.dmem (lf c.m0 5312) 16 fun i ↦ (keccakInstanceWeights s).getD i 0

/-- Their ranges. -/
abbrev kwR : List (Nat × Nat) := [(32, 40), (96, 104), (192, 200), (480, 488), (608, 616), (704, 712), (2432, 2440), (5312, 5696)]

/-- The run's blocks at the weights' loops: the batch weights `C`, the equality weights `Eb`. -/
abbrev bC (C Eb T Q : BitVec 64) (K : List Region) : List Region := (C, 38400) :: (Eb, 49152) :: bE T Q K

/-- **The loop of `chi_weights` after `j` positions**, at directive `i`. -/
structure ChAt [Host] (k : Nat) (c : LCall) (P : Ptrs3) (rw' T Q Eb C : BitVec 64) (s y b : E) (np nr : Nat) (cs : List E) (K : List Region) (d0 : DataMem) (sp : Sponge) (pf : List UInt8) (i j : Nat) (st : MachineState) : Prop where
  at_ : ∃ lines pv σ, AtL k c lines (bC C Eb T Q K) sp pf pv σ i st
  hd : Hd c P rw' T Q s np nr cs K d0 st.data
  kw : Kw c P Q Eb s y np nr st.data
  n64 : FW c.m0 st.data 64 2048
  bk : BK c b st.data
  eq : ElemsAt st.data.dmem Eb 2048 fun x ↦ (eqTable cs).getD x 0
  w : ElemsAt st.data.dmem C 1600 (chF (eqTable cs) b j)
  rbx : reg st.data .rbx = C
  r13 : reg st.data .r13 = c.l + BitVec.ofNat 64 11472
  rax : reg st.data .rax = BitVec.ofNat 64 (16 + 24 * j)
  rdi : reg st.data .rdi = BitVec.ofNat 64 j
  v13 : L2 st.data .mm13 (toF y).c0 (toF y).c1
  vb : L2 st.data .mm14 (toF b).c0 (toF b).c1 ∧ L2 st.data .mm15 (toF b).c2 ((toF b).c0 ^^^ (toF b).c1)
  vq : Kar3 st.data .mm0 .mm1 .mm2 (b * b)

end

public section

theorem L2.of [Kraken.Labels] {m : MachineData} {r : RegMm} {a b : BitVec 64} (h : XmmAt m r a b) : L2 m r a b := ⟨h 0 (by decide), h 1 (by decide)⟩

section
variable [Kraken.Labels] {c : LCall} {P : Ptrs3} {Q Eb : BitVec 64} {s y : E} {np nr : Nat} {m m' : MachineData} {K' : List Region} {W : List (Nat × Nat)}

theorem Kw.eff (H : Kw c P Q Eb s y np nr m) (E1 : Eff c K' W m.dmem m'.dmem) (hW : offR kwR W = true) : Kw c P Q Eb s y np nr m' := by
  have h := E1.fr hW
  exact ⟨fwSame h (by decide) H.np, fwSame h (by decide) H.pt, fwSame h (by decide) H.nr, fwSame h (by decide) H.q, fwSame h (by decide) H.eb, fwSame h (by decide) H.cap, fwSame h (by decide) H.y2, elemsFrame h (by decide) H.mu⟩

theorem els_eff {p : BitVec 64} {n sz : Nat} {f : Nat → E} (H : ElemsAt m.dmem p n f) (E1 : Eff c K' W m.dmem m'.dmem) (hp : (p, sz) ∈ K') (hn : 24 * n ≤ sz) : ElemsAt m'.dmem p n f :=
  Rows.ElemsAt.congr H fun i hi ↦ E1.blk hp _ (inRange_of_lt _ (show i < sz by omega))

omit [Kraken.Labels] in
/-- A block of zero bytes is a list of zeros. -/
theorem els_zero {d : DataMem} {p : BitVec 64} {n : Nat} (h : ∀ i < 24 * n, d.get? (p + BitVec.ofNat 64 i) = some 0) {f : Nat → E} (hf : ∀ i < n, f i = 0) : ElemsAt d p n f := fun i hi ↦ by
  rw [hf i hi]
  refine Rows.elemAt_iff.mpr fun k hk o ho ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ (by omega)]
  interval_cases k <;> interval_cases o <;> rfl

end

section
variable [Host] {k : Nat} {c : LCall} {P : Ptrs3} {rw' T Q : BitVec 64} {s y b : LeanVM.Parameters.E} {np nr : Nat} {cs : List LeanVM.Parameters.E} {K : List Region} {d0 : DataMem} {st s0 : MachineState} {M : MachineState → Prop}
  {sp : Sponge} {pf : List UInt8} {lines : Nat → BitVec 64 × Nat} {pv : VecHdr} {σ : RtState} {Su Sc Si : Nat}

/-- **The instance weights, the equality weights, the batch weights' block** (9484 to 9592). -/
theorem to_chi (hp : Placed code k) (he : LEntry c) (hmu : MuAtAt c.rt Su) (hSu : Fits c (Su + muFrame + powersFrame)) (heq : EqTableAbort c.rt Sc c.X) (hSc : 160 ≤ Sc) (hSe : Fits c (frameSize + stackFor 11 Sc)) (hca : CallocSpec c.rt Si)
    (hSi : Fits c Si) (hcs : cs.length = 11) (A : AtCall k c lines (bE T Q K) sp pf pv σ Layer.MuAt.muAtLabel 9485 st) (hd : Hd c P rw' T Q s np nr cs K d0 st.data) (vp : VP c y st.data) (am : AtMu2 c s y b st.data)
    (cont : ∀ st' Eb C, ChAt k c P rw' T Q Eb C s y b np nr cs K d0 sp pf 9592 0 st' → Goes k s0 M st') : Goes k s0 M st := by
  have hQ : (Q, 264) ∈ bE T Q K := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hKb : ∀ b ∈ K, b ∈ bE T Q K := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have hB : ∀ b ∈ bE T Q K, KeptB c (bE T Q K) b := fun _ h ↦ .inl h
  refine muAtG hmu hSu he A call_9484 (o := 5328) (p := 11472) am.rdi am.rsi (by decide) (by decide) (by decide) (by have := am.s; rwa [lf_eq] at this) fun s1 σ1 A1 sv1 E1 mu1 ↦ ?_
  have E1 := E1 (bE T Q K) hB
  have hd1 := hd.eff E1 (by decide) hQ hKb
  have vp1 := vp.eff E1 (by decide) (sv1 .r14 rfl)
  have bk1 : BK c b s1.data := am.bk.congr (E1.fr (R := [(160, 176), (352, 368), (384, 400)]) (by decide)) (by decide)
  have mu1 : ElemsAt s1.data.dmem (lf c.m0 5312) 16 fun i ↦ (keccakInstanceWeights s).getD i 0 := by rw [lf_eq]; exact mu1
  have g12 : reg s1.data .r12 = (toF b).c0 := (sv1 .r12 rfl).trans am.br.r12
  have g15 : reg s1.data .r15 = (toF b).c2 := (sv1 .r15 rfl).trans am.br.r15
  have gbx : reg s1.data .rbx = (toF b).c1 := (sv1 .rbx rfl).trans am.rbx
  have g13 : reg s1.data .r13 = c.l + BitVec.ofNat 64 11472 := (sv1 .r13 rfl).trans am.r13
  -- The call of `eq_table`.
  refine walk0 hp he A1 9497 (fx := []) eqRun (by decide) fun F hF s2 W2 b2 E2 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have C2 := W2.call he A1 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E2 := E2 (bE T Q K) hB
  have g2 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toEq.regs → reg s2.data r = v.eval _ := fun h ↦ W2.regs _ h
  have hd2 := hd1.eff E2 (by decide) hQ hKb
  have vp2 := vp1.eff E2 (by decide) ((g2 (v := .reg .r14) (by simp [toEq, ProveLayer.same])).trans rfl)
  have bk2 : BK c b s2.data := bk1.congr (E2.fr (R := [(160, 176), (352, 368), (384, 400)]) (by decide)) (by decide)
  have mu2 := elemsFrame (E2.fr (R := [(5312, 5696)]) (by decide)) (by decide) mu1
  have wd2 : ∀ {o : Nat} {v : Sym}, (0, o + 16, v) ∈ toEq.words → ∀ {z : BitVec 64}, v.eval (oE s1.data c [] [] [] (k + 9497)) = z → FW c.m0 s2.data o z.toNat := fun h _ e ↦ by
    have := W2.fw h e
    rwa [← lf_eq] at this
  have wn2 : ∀ {o o' n : Nat}, (0, o + 16, fL o') ∈ toEq.words → FW c.m0 s1.data o' n → n < 2 ^ 64 → FW c.m0 s2.data o n := fun {o o' n} h h' hn ↦ by
    have := wd2 h (z := BitVec.ofNat 64 n) (fe' h')
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  have lt : ∀ {o n : Nat}, FW c.m0 s1.data o n → n < 2 ^ 64 := fun h ↦ by rw [← h.2]; exact ProverX64V3Clmul.KeccakGkr.Skip.wordOf_lt8 _ _
  have f1432 : FW c.m0 s1.data 1432 np := hd1.tw (1432, _) (by simp [twL]); have f1440 : FW c.m0 s1.data 1440 P.point.toNat := hd1.tw (1440, _) (by simp [twL]); have f1448 : FW c.m0 s1.data 1448 nr := hd1.tw (1448, _) (by simp [twL])
  have f1320 : FW c.m0 s1.data 1320 Q.toNat := hd1.tw (1320, _) (by simp [twL]); have f1328 : FW c.m0 s1.data 1328 11 := hd1.tw (1328, _) (by simp [twL])
  have w736 : FW c.m0 s2.data 736 (toF b).c1.toNat := wd2 (v := .reg .rbx) (by simp [toEq]) gbx
  have w96 : FW c.m0 s2.data 96 np := wn2 (o' := 1432) (by simp [toEq]) f1432 (lt f1432)
  have w480 : FW c.m0 s2.data 480 P.point.toNat := wn2 (o' := 1440) (by simp [toEq]) f1440 (lt f1440)
  have w704 : FW c.m0 s2.data 704 nr := wn2 (o' := 1448) (by simp [toEq]) f1448 (lt f1448)
  have w608 : FW c.m0 s2.data 608 Q.toNat := wn2 (o' := 1320) (by simp [toEq]) f1320 (lt f1320)
  have hfr : ∀ q, InRange (c.l + BitVec.ofNat 64 2448) 24 q → scratchRet c.m0 c.N q := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact he.stk_ret (he.frameOk.1.frame_stack (show 2448 + j < 74480 by omega))
  refine eqTableG heq hSc he C2 call_9496 (xs := cs) (by omega) (by rw [hcs]; exact hSe) (o := 2448) ((g2 (v := .ptr 0 2448) (by simp [toEq])).trans rfl) (by decide) (by decide) (a := Q) ((g2 (v := fL 1320) (by simp [toEq])).trans (oE_fl f1320))
    ((g2 (v := fL 1328) (by simp [toEq])).trans ((fe' f1328).trans (by rw [hcs]))) (C2.run.block_area he C2.rsp C2.df (by rw [hcs]; exact hSe) hQ (by show 24 * cs.length ≤ 264; omega)) (.inl ?_) (fun i hi ↦ ?_)
    fun s3 σ3 l3 Eb A3 sv3 E3 w0 w8 w16 hq ↦ ?_
  · refine ProverX64V3Clmul.KeccakGkr.Prove.apart_of_bytes (by decide) (by omega) fun i hi hin ↦ ?_
    exact (C2.run.block_off he hQ (show InRange Q 264 _ from inRange_of_lt _ (by omega))).1 (hfr _ hin)
  · have h : ElemAt s2.data.dmem (Q + BitVec.ofNat 64 (24 * i)) (cs.getD i 0) := hd2.chal i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
    exact elem_words.mp h
  have E3 := E3 (bE T Q K) fun _ h ↦ h
  have h11 : 2 ^ cs.length = 2048 := by rw [hcs]; decide
  rw [h11] at A3 w0 w16 hq
  have hd3 := hd2.eff E3 (by decide) hQ hKb
  have vp3 := vp2.eff E3 (by decide) (sv3 .r14 rfl)
  have bk3 : BK c b s3.data := bk2.congr (E3.fr (R := [(160, 176), (352, 368), (384, 400)]) (by decide)) (by decide)
  have mu3 := elemsFrame (E3.fr (R := [(5312, 5696)]) (by decide)) (by decide) mu2
  have F3 := E3.fr (R := [(96, 104), (480, 488), (608, 616), (704, 712), (736, 744)]) (by decide)
  have eq3 : ElemsAt s3.data.dmem Eb 2048 fun x ↦ (eqTable cs).getD x 0 := fun x hx ↦ by
    show ElemAt _ _ ((eqTable cs).getD x 0)
    rw [ProverAsm.Mle.eqTable_getD cs (by rw [h11]; exact hx)]
    exact elem_of_eAt (hq x hx)
  have w2432 : FW c.m0 s3.data 2432 2048 := by show WordAt _ _ _ _; rw [lf_eq]; exact w0
  have w2440 : FW c.m0 s3.data 2440 Eb.toNat := by show WordAt _ _ _ _; rw [lf_eq]; exact w8
  have w2448 : FW c.m0 s3.data 2448 2048 := by show WordAt _ _ _ _; rw [lf_eq]; exact w16
  -- The call of `calloc`.
  refine walk0 hp he A3 9504 (fx := [.got "calloc"]) caRun (by decide) fun F hF s4 W4 b4 E4 ↦ ?_
  obtain rfl := List.mem_singleton.mp hF
  have C4 := W4.call he A3 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have E4 := E4 ((Eb, 49152) :: bE T Q K) fun _ h ↦ .inl h
  have g4 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toCa.regs → reg s4.data r = v.eval _ := fun h ↦ W4.regs _ h
  have wd4 : ∀ {o : Nat} {v : Sym}, (0, o + 16, v) ∈ toCa.words → ∀ {z : BitVec 64}, v.eval (oE s3.data c [.got "calloc"] [] [] (k + 9504)) = z → FW c.m0 s4.data o z.toNat := fun h _ e ↦ by
    have := W4.fw h e
    rwa [← lf_eq] at this
  have w32 : FW c.m0 s4.data 32 Eb.toNat := wd4 (v := fL 2440) (by simp [toCa]) (oE_fl w2440)
  have w64 : FW c.m0 s4.data 64 2048 := wd4 (v := fL 2448) (z := 2048#64) (by simp [toCa]) (fe' w2448)
  have sub4 : ∀ b ∈ bE T Q K, b ∈ (Eb, 49152) :: bE T Q K := fun _ h ↦ List.mem_cons_of_mem _ h
  have hd4 := hd3.eff E4 (by decide) (sub4 _ hQ) fun _ h ↦ sub4 _ (hKb _ h)
  have vp4 := vp3.eff E4 (by decide) ((g4 (v := .reg .r14) (by simp [toCa, ProveLayer.same])).trans rfl)
  have bk4 : BK c b s4.data := bk3.congr (E4.fr (R := [(160, 176), (352, 368), (384, 400)]) (by decide)) (by decide)
  have mu4 := elemsFrame (E4.fr (R := [(5312, 5696)]) (by decide)) (by decide) mu3
  have F4 := E4.fr (R := [(96, 104), (480, 488), (608, 616), (704, 712), (736, 744), (2432, 2440)]) (by decide)
  have eq4 := els_eff eq3 E4 (sz := 49152) (List.mem_cons_self ..) (by decide)
  refine callocG hca hSi he C4 (n := 38400) (by rw [show reg s4.data .rdi = _ from g4 (v := .lit 38400) (by simp [toCa]), show reg s4.data .rsi = _ from g4 (v := .lit 1) (by simp [toCa])]; exact (by decide : (BitVec.ofNat 64 38400).toNat * (BitVec.ofNat 64 1).toNat = 38400)) (by decide)
    (fun s5 N5 ↦ ?_) fun s5 N5 hz ↦ ?_
  · obtain ⟨σ5, a5⟩ := N5.at_
    refine walk0 hp he a5 0 (fx := [.red]) gRun (by decide) fun T hT s6 W6 b6 E6 ↦ ?_
    rcases List.mem_cons.mp hT with rfl | hT
    · have := W6.conds (raxZ, false) (by simp [toG])
      rw [raxZ_ev, show (oE _ c _ _ _ _).regs .rax = _ from N5.rax] at this
      cases this
    · obtain rfl := List.mem_singleton.mp hT
      exact refuse hp he (i := 10733) ⟨b6, W6.stop⟩ g0Run call_9503 rfl N5.null a5.pc W6.reach
  obtain ⟨σ5, a5⟩ := N5.at_
  generalize hC : reg s5.data .rax = C at *
  have E5 := N5.eff ((Eb, 49152) :: bE T Q K) fun _ h ↦ .inl h
  refine walk0 hp he a5 0 (fx := [.red]) gRun (by decide) fun F hF s6 W6 b6 E6 ↦ ?_
  have E6 := E6 (bC C Eb T Q K) fun _ h ↦ .inl h
  rcases List.mem_cons.mp hF with rfl | hF
  swap
  · obtain rfl := List.mem_singleton.mp hF
    have := W6.conds (raxZ, true) (by simp [toNull])
    rw [raxZ_ev, show (oE _ c _ _ _ _).regs .rax = _ from hC] at this
    exact absurd (eq_of_beq this) (hC ▸ N5.ne)
  have g6 : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ toG.regs → reg s6.data r = v.eval _ := fun h ↦ W6.regs _ h
  have kp5 : ∀ {r : Reg64} {z : BitVec 64}, calleeSaved r = true → (r, Sym.reg r) ∈ toEq.regs → (r, Sym.reg r) ∈ toCa.regs → reg s1.data r = z → reg s5.data r = z := fun h1 h2 h3 h4 ↦
    (N5.saved _ h1).trans ((g4 h3).trans ((sv3 _ h1).trans ((g2 h2).trans h4)))
  have q12 := kp5 (r := .r12) rfl (by simp [toEq, ProveLayer.same]) (by simp [toCa, ProveLayer.same]) g12
  have q15 := kp5 (r := .r15) rfl (by simp [toEq, ProveLayer.same]) (by simp [toCa, ProveLayer.same]) g15
  have q13 := kp5 (r := .r13) rfl (by simp [toEq, ProveLayer.same]) (by simp [toCa, ProveLayer.same]) g13
  have sub5 : ∀ b ∈ (Eb, 49152) :: bE T Q K, b ∈ bC C Eb T Q K := fun _ h ↦ List.mem_cons_of_mem _ h
  have hd5 := hd4.eff E5 (by decide) (sub4 _ hQ) fun _ h ↦ sub4 _ (hKb _ h)
  have vp5 := vp4.eff E5 (by decide) (N5.saved .r14 rfl)
  have bk5 : BK c b s5.data := bk4.congr (E5.fr (R := [(160, 176), (352, 368), (384, 400)]) (by decide)) (by decide)
  obtain ⟨u0, u1, z0, z1, z, p1, p2, p3, p4, p5, p6, p7, p8⟩ := vp5.parts
  have F5 := E5.fr (R := [(32, 40), (64, 72), (96, 104), (480, 488), (608, 616), (704, 712), (736, 744), (2432, 2440)]) (by decide)
  have F6 := E6.fr (R := [(32, 40), (64, 72), (96, 104), (480, 488), (608, 616), (704, 712), (736, 744), (2432, 2440)]) (by decide)
  have f736 : FW c.m0 s5.data 736 (toF b).c1.toNat := fwSame F5 (by decide) (fwSame F4 (by decide) (fwSame F3 (by decide) w736))
  have X := W6.xors rfl
  have sq := sq_limbs b
  have ev0 : LeafFill.xe (oE s5.data c [.red] [] [] (k + 0)) q0L = (toF (b * b)).c0 := by
    rw [q0L, xe_one, LeafFill.sqS_eval, sq.1]; exact congrArg _ q12
  have ev1 : LeafFill.xe (oE s5.data c [.red] [] [] (k + 0)) q1L = (toF (b * b)).c1 := by
    rw [q1L, xe_one, LeafFill.sqS_eval, sq.2.1]; exact congrArg _ q15
  have ev2 : LeafFill.xe (oE s5.data c [.red] [] [] (k + 0)) q2L = (toF (b * b)).c2 := by
    rw [q2L, sqP_eval, sq.2.2, oE_fl f736]
    exact congrArg (_ ^^^ ·) (congrArg _ q15)
  have bk5' := bk5
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := bk5
  rw [lf8] at k1 k3
  have x13 := X (.mm13, [fL 512, fL 192], [fL 520, fL 200]) (by simp)
  have x14 := X (.mm14, [fL 384], [fL 392]) (by simp)
  have x15 := X (.mm15, [fL 352], [fL 360]) (by simp)
  have x0 := X (.mm0, q0L, q1L) (by simp)
  have x1 := X (.mm1, q2L, q0L ++ q1L) (by simp)
  have x2 := X (.mm2, q0L ++ q2L, q1L ++ q2L) (by simp)
  simp only [xe_one, xe_two, LeafFill.xe_append, ev0, ev1, ev2, oE_fl p1, oE_fl p2, oE_fl p3, oE_fl p4, oE_fl k0, oE_fl k1, oE_fl k2, oE_fl k3, p6, p7] at x13 x14 x15 x0 x1 x2
  have y2 : FW c.m0 s6.data 192 (toF y).c2.toNat := by
    have := W6.fw (o := 208) (v := s7) (by simp [toG]) (p8 _ (oE_fl p5) rfl)
    rwa [← lf_eq] at this
  have kk : ∀ {o n : Nat}, inR [(32, 40), (64, 72), (96, 104), (480, 488), (608, 616), (704, 712), (736, 744), (2432, 2440)] o 8 = true → FW c.m0 s4.data o n → FW c.m0 s6.data o n := fun h h' ↦ fwSame F6 h (fwSame F5 h h')
  refine cont s6 Eb C ⟨⟨_, _, _, b6, W6.stop⟩, hd5.eff E6 (by decide) (sub5 _ (sub4 _ hQ)) fun _ h ↦ sub5 _ (sub4 _ (hKb _ h)), ⟨kk (by decide) (fwSame F4 (by decide) (fwSame F3 (by decide) w96)), kk (by decide) (fwSame F4 (by decide) (fwSame F3 (by decide) w480)),
      kk (by decide) (fwSame F4 (by decide) (fwSame F3 (by decide) w704)), kk (by decide) (fwSame F4 (by decide) (fwSame F3 (by decide) w608)), kk (by decide) w32, kk (by decide) (fwSame F4 (by decide) w2432), y2,
      elemsFrame (E6.fr (R := [(5312, 5696)]) (by decide)) (by decide) (elemsFrame (E5.fr (R := [(5312, 5696)]) (by decide)) (by decide) mu4)⟩, kk (by decide) w64,
    bk5'.congr (E6.fr (R := [(160, 176), (352, 368), (384, 400)]) (by decide)) (by decide), els_eff (els_eff eq4 E5 (sz := 49152) (List.mem_cons_self ..) (by decide)) E6 (sz := 49152) (sub5 _ (List.mem_cons_self ..)) (by decide), ?_,
    (g6 (v := .reg .rax) (by simp [toG])).trans hC, (g6 (v := .reg .r13) (by simp [toG, ProveLayer.same])).trans q13, g6 (v := .lit 16) (by simp [toG]), g6 (v := .lit 0) (by simp [toG]), .of x13, ⟨.of x14, .of x15⟩, ⟨.of x0, .of x1, .of x2⟩⟩
  refine els_eff (els_zero (fun i hi ↦ ?_) fun i _ ↦ chF_zero _ _ i) E6 (sz := 38400) (List.mem_cons_self ..) (by decide)
  have := hz i (by rw [List.length_replicate]; exact hi)
  rwa [List.getElem_replicate] at this

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.to_chi
