module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotLoop
public import ProverX64V3Clmul.KeccakGkr.OpenFn.End
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Kit
import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Heavy

/-!
# `open`: a round over the slot sends its two values and draws the challenge (x86-64)

`slot_send`: from `2748` to `2997`, or to a refused allocation of `add_scalar`'s. The challenge is at the kit's offset `192`. The transcript's tag is `0`, so the code takes the branch of `duplex`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec duplexSym addScalarSym addScalarStack)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The frame's words of a round over the slot that no step writes, by the kit's offsets: those of the end, and the address of the transcript's waiting challenge. -/
abbrev Wsl (c : OCall) (inP ptP : BitVec 64) (sl : BitVec 64 × Nat) : List (Nat × BitVec 64) := (408, c.ps + 8#64) :: Wen c inP ptP sl

/-- The slots' point: its capacity, its address, its length. -/
abbrev Wpt (np : BitVec 64 × Nat) (r : Nat) : List (Nat × BitVec 64) := [(104, BitVec.ofNat 64 np.2), (112, np.1), (120, BitVec.ofNat 64 r)]

/-- The ranges of the frame that the stretch writes. -/
abbrev slDt : List (Nat × Nat) := (192, 216) :: slDs

/-- **The challenge is drawn** (directive `2997`): the tables are not folded yet. -/
structure SlDrawn [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (sl wt : BitVec 64 × Nat) (N : Nat) (ch : E) (s st : MachineState) : Prop where
  at_ : AtL k c lines bl sp pf pv σ 2997 st
  stay : Stay c bl slDt s.data.dmem st.data.dmem
  ws : FWs c st.data.dmem [(24, sl.1), (624, BitVec.ofNat 64 N)]
  ch : EAt st.data.dmem (c.l + BitVec.ofNat 64 192) ch
  r12 : reg st.data .r12 = wt.1
  r15 : reg st.data .r15 = BitVec.ofNat 64 N
  rbp : reg st.data .rbp = BitVec.ofNat 64 wt.2

end

public section

section
variable {c : OCall} {bl : List Region} {dr dr' : List (Nat × Nat)} {d d' : DataMem}

/-- Words of the frame off the ranges. -/
theorem Stay.fws (h : Stay c bl dr d d') {ws : List (Nat × BitVec 64)} (hF : FWs c d ws) (ho : ((ws.map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl) : FWs c d' ws := fun p hp ↦ by
  obtain ⟨h1, h2⟩ := offW_of ho p hp
  refine (hF p hp).of_agree fun i hi ↦ ?_
  rw [Prove.add_add_ofNat]
  exact h.fr _ (by omega) fun ab hab hin ↦ by have := h2 ab hab; omega

/-- An element in the frame off the ranges. -/
theorem Stay.eAt (h : Stay c bl dr d d') {o : Nat} {x : E} (hx : EAt d (c.l + BitVec.ofNat 64 o) x) (ho : (decide (o + 24 ≤ 840) && dr.all fun ab ↦ decide (o + 24 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl) : EAt d' (c.l + BitVec.ofNat 64 o) x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at ho
  refine eAt_move hx fun t ht ↦ ?_
  rw [Prove.add_add_ofNat]
  exact h.fr _ (by omega) fun ab hab hin ↦ by have := ho.2 ab hab; omega

/-- Wider ranges. -/
theorem Stay.cover (h : Stay c bl dr d d') (hd : (dr.all fun ab ↦ dr'.any fun ab' ↦ decide (ab'.1 ≤ ab.1) && decide (ab.2 ≤ ab'.2)) = true := by rfl) : Stay c bl dr' d d' :=
  ⟨fun j hj ho ↦ h.fr j hj fun ab hab hin ↦ by
    obtain ⟨ab', h1, h2⟩ := List.any_eq_true.mp (List.all_eq_true.mp hd ab hab)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ho ab' h1 ⟨by omega, by omega⟩, h.bl⟩

end

section
variable [Host] {k S Sa : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ σ' : RtState} {st st' : MachineState}

theorem Ke.stay (he : OEntry c) (R : ORun c lines bl sp pf pv σ st.data) {rs : List Reg64} {dr : List (Nat × Nat)} (K : Ke c rs dr (fun _ ↦ False) (fun _ ↦ False) σ σ' st st') : Stay c bl dr st.data.dmem st'.data.dmem :=
  stay_of he R K.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩

/-- What a walk that writes the frame only keeps. -/
theorem Went.stay (he : OEntry c) (R : ORun c lines bl sp pf pv σ st.data) {env : Env} {T : To} (W : Went k c lines bl sp pf pv σ env T st st') (h : T.hp = [] := by rfl) : Stay c bl ((0, 16) :: T.fr) st.data.dmem st'.data.dmem :=
  stay_of he R W.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 h⟩

/-- **A round over the slot sends its two values and draws the challenge.** -/
theorem slot_send (hp : Placed openCode k) (he : OEntry c) (hadd : AddScalarAt c.rt Sa) (hSa : Fits c (addScalarStack Sa)) (hdup : DuplexSpec) (H : AtL k c lines bl sp pf pv σ 2748 st) {r : Nat} (hr : r < 6) {sl wt : BitVec 64 × Nat} {a b : Array E}
    (T : SlTabs bl sl wt a b (2 ^ (6 - r)) st.data.dmem) (fp : FWs c st.data.dmem [(376, c.ps)]) (rax : reg st.data .rax = wt.1) (rcx : reg st.data .rcx = BitVec.ofNat 64 wt.2) (r12 : reg st.data .r12 = BitVec.ofNat 64 (64 * 2 ^ (6 - r)))
    (r13 : reg st.data .r13 = BitVec.ofNat 64 (64 * 2 ^ (6 - r))) (r14 : reg st.data .r14 = sl.1) (hgr : sp.ground = none) (hlen : pf.length + 24 < 2 ^ 61) {v : E × E} (hv : slPart a b (2 ^ (5 - r)) 0 = v) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ pv' σ', SlDrawn k c lines bl (sampled (observed (observed sp v.1) v.2)).2 (pf ++ v.1.toBytes ++ v.2.toBytes) pv' σ' sl wt (64 * 2 ^ (6 - r)) (sampled (observed (observed sp v.1) v.2)).1 st st') st := by
  have hzb : ∀ y : E, y.toBytes.length = 24 := fun _ ↦ rfl
  have hnw : ∀ o, o + 24 ≤ 840 → NoWrap (c.l + BitVec.ofNat 64 o) 24 := fun o ho ↦ by
    have h1 := he.l_ok.2
    have h2 := he.rsp_toNat.2.1
    unfold NoWrap
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  refine (eventually_reaches (slot_loop hp he H hr T rax rcx r12 r13 r14)).bind fun s1 ⟨⟨H1, K1, A1, f1⟩, h1⟩ ↦ ?_
  have Y1 := K1.stay he H.run
  rw [hv] at A1
  refine (eventually_reaches (slot_red hp he H1 A1 (Y1.fws fp))).bind fun s2 ⟨⟨H2, K2, z1, z2, rbx2, rdi2, rsi2⟩, h2⟩ ↦ ?_
  have Y2 := K2.stay he H1.run
  have f2 := Y2.fws f1
  -- The value at zero is sent.
  refine H2.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 2973)).toBitVec (known := []) (walkOk.ex okslF) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ ?_, trivial⟩
  have H3 := W3.call he H2 (ours0 rfl) (l := addScalarSym) (j := 2973) rfl rfl
  have Y3 := W3.stay he H2.run
  refine H3.addScalar hadd hSa he (h1.trans (h2.trans W3.reach)) slot_calls.1 (W3.sam rdi2 (by simp [toSlF, OpenFn.same])) (o := 272) (W3.sam rsi2 (by simp [toSlF, OpenFn.same])) (by decide) (by decide) (x := v.1)
    (Mle.MleEval.bytes_of_eAt (hnw 272 (by decide)) (Y3.eAt z1)) hgr (by omega) fun s4 σ4 pv4 H4 r4 Y4 h4 ↦ ?_
  have rbx4 : reg s4.data .rbx = c.ps := (r4 .rbx rfl).trans (W3.sam rbx2 (by simp [toSlF, OpenFn.same]))
  -- The value at infinity is sent.
  refine H4.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 2976)).toBitVec (known := []) (walkOk.ex okslG) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s5 W5 _ ↦ ?_, trivial⟩
  have H5 := W5.call he H4 (ours0 rfl) (l := addScalarSym) (j := 2976) rfl rfl
  have Y5 := W5.stay he H4.run
  have hg1 := (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground sp v.1).trans hgr
  refine H5.addScalar hadd hSa he (h4.trans W5.reach) slot_calls.2.1 (W5.reg (v := .reg .rbx) (by simp [toSlG]) rbx4) (o := 320) (W5.reg (v := .ptr 0 320) (by simp [toSlG]) (ev_vptr 320)) (by decide) (by decide) (x := v.2)
    (Mle.MleEval.bytes_of_eAt (hnw 320 (by decide)) (Y5.eAt (Y4.eAt (Y3.eAt z2)))) hg1 (by rw [List.length_append, hzb]; omega) fun s6 σ6 pv6 H6 r6 Y6 h6 ↦ ?_
  have rbx6 : reg s6.data .rbx = c.ps := (r6 .rbx rfl).trans (W5.sam rbx4 (by simp [toSlG, OpenFn.same]))
  have hg2 := (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground (observed sp v.1) v.2).trans hg1
  -- The tag is empty, and the challenge is drawn.
  refine H6.tag hp he (R0 := .rbx) (j := 2978) (by simp [noRax]) rbx6 (by
    have h := okslT
    split at h
    · next lv e => exact ⟨lv, e, h⟩
    · cases h) fun s7 H7 rax7 r7 L7 h7 ↦ ?_
  rw [taken_none hg2] at H7
  rw [show tagOf (observed (observed sp v.1) v.2) = 0 by unfold tagOf; rw [hg2]; rfl] at rax7
  have Y7 : Stay c bl [(0, 16)] s6.data.dmem s7.data.dmem := stay_of he H6.run L7 (fun _ h ↦ h) (fun _ h ↦ h) fun b hb q hq ↦ ⟨id, fun h ↦ (H6.run.blOff b hb q hq).2.1 (Nat.lt_of_lt_of_le h (by decide))⟩
  have rbx7 := (r7 .rbx (by simp [noRax])).trans rbx6
  have f7 := Y7.fws (Y6.fws (Y5.fws (Y4.fws (Y3.fws f2))))
  refine H7.go hp he [] [] (vals [BitVec.ofNat 64 (64 * 2 ^ (6 - r)), wt.1, BitVec.ofNat 64 wt.2]) (Host.addrOf (k + 2997)).toBitVec (known := [(.rax, .lit 0)]) (walkOk.ex okslH) trivial trivial (fun _ _ _ _ h ↦ by cases h) ⟨rax7, trivial⟩ ⟨f7.get 2 rfl, f7.get 1 rfl, f7.get 3 rfl, trivial⟩ trivial trivial
    trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s8 W8 _ ↦ ?_, trivial⟩
  have H8 := W8.call he H7 (ours0 rfl) (l := duplexSym) (j := 2997) rfl rfl
  have Y8 := W8.stay he H7.run
  refine H8.duplex hdup he (h6.trans (h7.trans W8.reach)) (o := 192) (W8.reg (v := .ptr 0 192) (by simp [toSlH]) (ev_vptr 192)) (W8.reg (v := .reg .rbx) (by simp [toSlH]) rbx7) (by decide) (by decide) hg2 fun s9 H9 r9 Y9 z9 h9 ↦ ?_
  have Y38 := ((((Y3.trans Y4).trans Y5).trans Y6).trans Y7).trans Y8
  exact .done _ (.inl ⟨pv6, σ6, H9, ((Y1.cover).trans Y2.cover).trans ((Y38.cover).trans Y9.cover), (Y9.fws (Y8.fws f7)).pick [0, 4] rfl, Mle.MleEval.eAt_of_bytes (hnw 192 (by decide)) z9,
    (r9 .r12 rfl).trans (W8.reg (v := .var 1) (by simp [toSlH]) rfl), (r9 .r15 rfl).trans (W8.reg (v := .var 0) (by simp [toSlH]) rfl), (r9 .rbp rfl).trans (W8.reg (v := .var 2) (by simp [toSlH]) rfl)⟩)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slot_send
