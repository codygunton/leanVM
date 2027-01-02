module

public import ProverAsm.Whir.Open.Target.Scale
public import ProverAsm.Whir.Open.Target.Walks
import all ProverAsm.Whir.Open.Target.Walks
import ProverAsm.Whir.X64.FoldRows.Body
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The finished ring claim goes into its block: up to the other claims (x86-64)

From directive 1891 to 2051. The point's `Vec` and the scaled weights go to the frame at 5248 and from there into the block. The target goes to the block's last 24 bytes. The ring switch's block is freed and the span dropped.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Field.Lanes (lw0 lw1 lw2)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The ring claim's 4632 bytes at `p`**: the `Vec` of its point, and the scaled weights. -/
structure ClaimAt (a : OpenArgs) (pt : BitVec 64 × Nat) (ct : Nat) (sw : List E) (d : DataMem) (p : BitVec 64) : Prop where
  words : WordAt d (p + BitVec.ofNat 64 0) 8 ct ∧ WordAt d (p + BitVec.ofNat 64 8) 8 pt.1.toNat ∧ WordAt d (p + BitVec.ofNat 64 16) 8 a.point.length
  weights : EsAt d (p + BitVec.ofNat 64 24) sw

/-- The words that stay from 1998 on, with the ring claim's block at `p`. -/
def doneW (a : OpenArgs) (pw p : BitVec 64) : List (Nat × Nat) := (136, 1) :: (24, 1) :: (104, p.toNat) :: (40, 4656) :: powW a pw

/-- The offsets of `doneW`. -/
def doneO : List Nat := 136 :: 24 :: 104 :: 40 :: powO

end

public section

/-- A copy of the claim's bytes is the claim. -/
theorem ClaimAt.copied {a : OpenArgs} {pt : BitVec 64 × Nat} {ct : Nat} {sw : List E} {d d' : DataMem} {p q : BitVec 64} (h : ClaimAt a pt ct sw d p) (hl : sw.length = 192) (hw : NoWrap q 4632)
    (hc : ∀ i < 4632, d'.get? (q + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : ClaimAt a pt ct sw d' q :=
  ⟨⟨word_copied h.words.1 (by decide) hc, word_copied h.words.2.1 (by decide) hc, word_copied h.words.2.2 (by decide) hc⟩,
    es_copied (n := 4608) h.weights (by rw [hl]) (by
      unfold NoWrap at hw ⊢
      rw [toNat_add_ofNat _ _ (by omega)]
      omega) fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hc _ (by omega)⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {own : List (BitVec 64 × Nat)} {s : Sponge} {ws : List (Nat × Nat)} {s0 st st' : MachineState}
  {R : MachineState → Prop} {sb pt : BitVec 64 × Nat} {pw p q : BitVec 64} {cb ct : Nat} {fp : E} {cw sw : List E}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Bag'" => Bag rt S σ T pool wp tb cell sc a m0 d1 (kbOf a pt ct pw)
local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k

/-- **From 1891 to 1948**: the finished claim is in the block. -/
theorem to_target (E : Env') (hN : NewBlock a pt ct pw p own)
    (h : Sc rt S σ T pool wp tb cell sc a m0 d1 (kbOf a pt ct pw) σ' own s ((192, (lw0 fp).toNat) :: (200, (lw1 fp).toNat) :: (10280, ct) :: (10288, pt.1.toNat) :: (10296, a.point.length) :: (32, pw.toNat + 24) :: newW a sb cb pw p)
      q (Kraken.label! "memcpy").toBitVec fp cw 192 st.data) (h8 : TwoLanes st.data .mm8) (hsw : EsAt st.data.dmem (slot m0 openFrame 640) sw) (hl : sw.length = 192)
    (hpc : st.pc = Host.addrOf (k + 1891)) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 1948) → Bag' [] openFrame σ' own s ((32, pw.toNat + 24) :: newW a sb cb pw p) st'.data → ClaimAt a pt ct sw st'.data.dmem p →
      reg st'.data .rbp = p → reg st'.data .r12 = 1#64 → reg st'.data .r14 = q → reg st'.data .r13 = 0#64 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨e0, x0, y0, u0⟩ := h.mm0
  obtain ⟨e1, x1, y1, u1, -⟩ := h.mm1
  obtain ⟨e2, x2, y2, u2, -⟩ := h.mm2
  obtain ⟨e8, x8, y8, u8⟩ := h8
  obtain ⟨e10, x10, y10, u10, -⟩ := h.mm10
  have b := h.bag
  have T14 : GotTmpl 16 S m0 t14 "memcpy" [reg st.data .rax, x0.eval e0, y0.eval e0, x1.eval e1, y1.eval e1, x2.eval e2, y2.eval e2, x8.eval e8, y8.eval e8, x10.eval e10, y10.eval e10] [] st.data.dmem := .nil (by decide) rfl
  refine b.walk E (Nat.le_refl 16) T14 w14 hpc rfl rfl ⟨h.rbp, rfl, trivial⟩ trivial ⟨got_base T14, trivial⟩ rfl
    ⟨vec_two u0 rfl rfl, vec_two u1 rfl rfl, vec_two u2 rfl rfl, vec_two u8 rfl rfl, vec_two u10 rfl rfl, trivial⟩ ⟨al_slot E T14 192 (by decide) (by decide), trivial⟩ ⟨rfl, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, trivial⟩
  obtain ⟨b1, f1, -⟩ := b.leaf (ws' := (10280, ct) :: (10288, pt.1.toNat) :: (10296, a.point.length) :: (32, pw.toNat + 24) :: newW a sb cb pw p) (fs' := []) (f' := openFrame + 8) E (Nat.le_refl 16) T14 hl1
    [(0, 0, 8), (0, 200, 216)] (o := 0) (wo := 10280 :: 10288 :: 10296 :: 32 :: newO) (by sub_words) (fun _ h ↦ absurd h List.not_mem_nil) rfl (by decide +kernel)
  have e1 : EsAt s1.data.dmem (slot m0 openFrame 640) sw := es_frame (n := 4608) f1 hsw (by rw [hl]) (by decide +kernel)
  refine b1.copy (ws' := (10280, ct) :: (10288, pt.1.toNat) :: (10296, a.point.length) :: (32, pw.toNat + 24) :: newW a sb cb pw p) (fs' := []) (n := 4608) E (o := 5272) (D := slot m0 openFrame 640) (by decide) (by decide) hl1.2.2.1
    (leaf_slot T14 hl1 5272 (by decide +kernel)) (by rw [tmpl_reg hl1 (r := .rdx) (v := .lit 4608) (by decide +kernel)]; rfl) (leaf_slot T14 hl1 640 (by decide +kernel)) (slot_map E b1.hold.kept (by decide))
    (slot_apart E (by decide) (by decide) (by decide)) (fun _ h ↦ h) (fun _ h ↦ h) (wo := 10280 :: 10288 :: 10296 :: 32 :: newO) rfl (by decide +kernel) hr1 fun s2 hpc2 b2 _ _ hsv2 hcp2 hr2 ↦ ?_
  rw [hl1.2.2.2] at hpc2
  have e2 : EsAt s2.data.dmem (slot m0 openFrame 5272) sw := es_copied (n := 4608) e1 (by rw [hl]) (slot_map E b2.hold.kept (by decide)).2 hcp2
  -- The point's `Vec` joins the weights.
  have hct : (BitVec.ofNat 64 ct).toNat = ct := ofNat_wd (b2.get 10280 rfl)
  have hlen : (BitVec.ofNat 64 a.point.length).toNat = a.point.length := ofNat_wd (b2.get 10296 rfl)
  have T15 : GotTmpl 16 S m0 t15 "memcpy" [reg s2.data .rbx, BitVec.ofNat 64 ct, pt.1, BitVec.ofNat 64 a.point.length, p] [] s2.data.dmem := .nil (by decide) rfl
  refine b2.walk E (Nat.le_refl 16) T15 w15 hpc2 rfl rfl ⟨(hsv2 .rbp rfl).trans (tmpl_reg hl1 (r := .rbp) (v := .label "memcpy") (by decide +kernel)), rfl, trivial⟩
    ⟨fw_ok T15 b2 (v := ct) rfl hct, fw_ok T15 b2 (v := pt.1.toNat) rfl rfl, fw_ok T15 b2 (v := a.point.length) rfl hlen, fw_ok T15 b2 (v := 0) rfl rfl, fw_ok T15 b2 (v := p.toNat) rfl rfl, trivial⟩
    ⟨got_base T15, trivial⟩ rfl trivial ⟨al_slot E T15 5248 (by decide) (by decide), trivial⟩ ⟨rfl, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
  obtain ⟨b3, f3, -⟩ := b2.leaf (ws' := (32, pw.toNat + 24) :: newW a sb cb pw p) (fs' := []) (f' := openFrame + 8) E (Nat.le_refl 16) T15 hl3
    [(0, 0, 8), (0, 5256, 5280)] (o := 0) (wo := 32 :: newO) (by sub_words) (fun _ h ↦ h) rfl (by decide +kernel)
  have c3 : ClaimAt a pt ct sw s3.data.dmem (slot m0 openFrame 5248) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> rw [slot_off]
    · exact leaf_ofr T15 hl3 5248 (.var 20) (n := ct) (by decide +kernel) rfl hct
    · exact leaf_ofr T15 hl3 5256 (.var 21) (n := pt.1.toNat) (by decide +kernel) rfl rfl
    · exact leaf_ofr T15 hl3 5264 (.var 22) (n := a.point.length) (by decide +kernel) rfl hlen
    · exact es_frame (n := 4608) f3 e2 (by rw [hl]) (by decide +kernel)
  have hsrc := blk_source E b3 (n := 4632) hN.held (x := 0) (o := 5248) (by show 0 + 4632 ≤ 4656; decide) (by decide) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsrc
  refine b3.copyB (n := 4632) E hN.held (by show 4632 ≤ 4656; decide) (by decide) taken_kb hN.out (D := slot m0 openFrame 5248) hl3.2.2.1 (tmpl_reg hl3 (r := .rdi) (v := .var 23) (by decide +kernel))
    (by rw [tmpl_reg hl3 (r := .rdx) (v := .lit 4632) (by decide +kernel)]; rfl) (leaf_slot T15 hl3 5248 (by decide +kernel)) (slot_map E b3.hold.kept (by decide)) hsrc.2.symm
    (wo := 32 :: newO) rfl (by decide +kernel) hr3 fun s4 hpc4 b4 _ hsv4 hcp4 hr4 ↦ ?_
  rw [hl3.2.2.2] at hpc4
  exact cont s4 hpc4 b4 (c3.copied hl hsrc.1.2 hcp4) ((hsv4 .rbp rfl).trans (tmpl_reg hl3 (r := .rbp) (v := .var 23) (by decide +kernel)))
    ((((hsv4 .r12 rfl).trans (tmpl_reg hl3 (r := .r12) (v := .reg .r12) (by decide +kernel))).trans (hsv2 .r12 rfl)).trans ((tmpl_reg hl1 (r := .r12) (v := .reg .r12) (by decide +kernel)).trans h.r12))
    ((((hsv4 .r14 rfl).trans (tmpl_reg hl3 (r := .r14) (v := .reg .r14) (by decide +kernel))).trans (hsv2 .r14 rfl)).trans ((tmpl_reg hl1 (r := .r14) (v := .reg .r14) (by decide +kernel)).trans h.r14))
    ((hsv4 .r13 rfl).trans (tmpl_reg hl3 (r := .r13) (v := .lit 0) (by decide +kernel))) hr4

/-- **From 1948 to 2051**: the ring switch's block is freed, the span is dropped, and the target is in registers. -/
theorem to_claims (E : Env') (hN : NewBlock a pt ct pw p own) (hsb : sb ∈ own) (hsp : sb ≠ (p, 4656)) (hso : sb ∉ kbOf a pt ct pw) (hcb : cb ≠ 0) (hl : sw.length = 192)
    (b : Bag' [] openFrame σ' own s ((32, pw.toNat + 24) :: newW a sb cb pw p) st.data) (hc : ClaimAt a pt ct sw st.data.dmem p)
    (hbp : reg st.data .rbp = p) (h12 : reg st.data .r12 = 1#64) (h14 : reg st.data .r14 = q) (hq : q.toNat = sb.1.toNat + 1560) (h13 : reg st.data .r13 = 0#64)
    (hpc : st.pc = Host.addrOf (k + 1948)) (hr : Reaches s0 st)
    (cont : ∀ st' σ'' own', st'.pc = Host.addrOf (k + 2051) → Bag' [] openFrame σ'' own' s (doneW a pw p) st'.data → NewBlock a pt ct pw p own' → ClaimAt a pt ct sw st'.data.dmem p →
      reg st'.data .r12 = 1#64 → reg st'.data .r13 = 4656#64 → reg st'.data .rbx = a.claims → TwoLanes st'.data .mm0 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨u, hu⟩ := some_word (slot_map E b.hold.kept (o := 192) (n := 8) (by decide)).1
  obtain ⟨v, hv⟩ := some_word (slot_map E b.hold.kept (o := 200) (n := 8) (by decide)).1
  have b' := (b.word (o := 200) hv).word (o := 192) hu
  have hpw : (BitVec.ofNat 64 (pw.toNat + 24)).toNat = pw.toNat + 24 := ofNat_wd (b.get 32 rfl)
  have hcb' : (BitVec.ofNat 64 cb).toNat = cb := ofNat_wd (b.get 48 rfl)
  have T16 : GotTmpl 16 S m0 t16 "free" [p, reg st.data .rbx, q, u, v, BitVec.ofNat 64 (pw.toNat + 24), BitVec.ofNat 64 cb, sb.1] [(p, 4656)] st.data.dmem :=
    .blk (e := (p, 4656)) (Nat.le_refl 16) E b (by decide) hN.held (Nat.le_refl _) (by decide) rfl
  refine b'.walk E (Nat.le_refl 16) T16 w16 hpc rfl rfl ⟨hbp.trans (BitVec.add_zero p).symm, rfl, h12, h14, h13, trivial⟩
    ⟨fw_ok T16 b' (v := u.toNat) rfl rfl, fw_ok T16 b' (v := v.toNat) rfl rfl, fw_ok T16 b' (v := pw.toNat + 24) rfl hpw, fw_ok T16 b' (v := 1) rfl rfl, fw_ok T16 b' (v := sb.1.toNat + 1560) rfl hq, fw_ok T16 b' (v := 4656) rfl rfl,
      fw_ok T16 b' (v := cb) rfl hcb', fw_ok T16 b' (v := sb.1.toNat) rfl rfl, trivial⟩
    ⟨got_base T16, trivial⟩ rfl trivial ⟨al_slot E T16 192 (by decide) (by decide), trivial⟩ ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, fun s1 hl1 hr1 ↦ ?_, fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · have hc : (!CmpOp.apply .eq .W64 q q) = true := hl1.2.1.1
    exact absurd rfl (of_decide_eq_true (not_eq_test hc).symm)
  · have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 cb) (BitVec.ofNat 64 cb)) (BitVec.ofNat 64 0) = true := hl1.2.1.1
    have h0 : BitVec.ofNat 64 cb = 0 := of_decide_eq_true ((test_zero _).symm.trans hc)
    exact absurd (hcb'.symm.trans (congrArg BitVec.toNat h0)) hcb
  obtain ⟨b1, -, k1⟩ := b'.leafB (e := (p, 4656)) (n := 4656) (ws' := (104, p.toNat) :: (40, 4656) :: powW a pw) (fs' := []) (f' := openFrame + 8) E T16 hN.held (Nat.le_refl _) taken_kb hN.out hl1
    [(0, 0, 8), (0, 144, 152), (0, 32, 40), (2, 4632, 4656)] 4632 (o := 0) (wo := 104 :: 40 :: powO) (sub_skip (sub_skip (sub_skip (sub_cons (.tail _ (.head _)) (sub_cons (.tail _ (.tail _ (.tail _ (.head _)))) (sub_skip (sub_skip (sub_skip (sub_skip (sub_skip (sub_skip (sub_skip fun _ h ↦ h)))))))))))) (fun _ h ↦ h) rfl (by decide +kernel)
  have b1' : Bag' [] (openFrame + 8) σ' own s (doneW a pw p) s1.data :=
    (b1.word (leaf_ofr T16 hl1 24 (.lit 1) (n := 1) (by decide +kernel) rfl rfl)).word (leaf_ofr T16 hl1 136 (.lit 1) (n := 1) (by decide +kernel) rfl rfl)
  have hbl := (blk_source E b1' (n := 4632) hN.held (x := 0) (o := 5248) (by show 0 + 4632 ≤ 4656; decide) (by decide) (by decide)).1.2
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hbl
  have c1 : ClaimAt a pt ct sw s1.data.dmem p := hc.copied hl hbl fun i hi ↦ k1 i hi (by omega)
  refine b1'.free E hsb taken_kb hso hl1.2.2.1 (tmpl_reg hl1 (r := .rdi) (v := .var 26) (by decide +kernel)) (wo := doneO) rfl (by decide +kernel) hr1 fun s2 σ2 hpc2 b2 o2 hsv2 hr2 ↦ ?_
  rw [hl1.2.2.2] at hpc2
  have hN2 : NewBlock a pt ct pw p (own.filter (· ≠ sb)) := ⟨List.mem_filter.mpr ⟨hN.held, decide_eq_true fun h ↦ hsp h.symm⟩, hN.out⟩
  have c2 : ClaimAt a pt ct sw s2.data.dmem p := c1.copied hl hbl ((Eqs.ofOwn o2 (.inr ⟨_, hN2.held, rfl, Nat.le_refl _⟩)).mono (show 4632 ≤ 4656 by decide))
  -- The span.
  obtain ⟨v1, g1⟩ := some_word (slot_map E b2.hold.kept (o := 472) (n := 8) (by decide)).1
  obtain ⟨v2, g2⟩ := some_word (slot_map E b2.hold.kept (o := 448) (n := 8) (by decide)).1
  obtain ⟨v3, g3⟩ := some_word (slot_map E b2.hold.kept (o := 456) (n := 8) (by decide)).1
  obtain ⟨v4, g4⟩ := some_word (slot_map E b2.hold.kept (o := 464) (n := 8) (by decide)).1
  have b2' := (((b2.word (o := 472) g1).word (o := 448) g2).word (o := 456) g3).word (o := 464) g4
  have T17 : GotTmpl 16 S m0 t17 "free" [1#64, p, v1, 2#64, v2, v3, v4, a.stackVec] [] s2.data.dmem := .nil (by decide) rfl
  refine b2'.walk E (Nat.le_refl 16) T17 w17 hpc2 rfl rfl ⟨(hsv2 .r12 rfl).trans (tmpl_reg hl1 (r := .r12) (v := .lit 1) (by decide +kernel)), trivial⟩
    ⟨fw_ok T17 b2' (v := 1) rfl rfl, fw_ok T17 b2' (v := p.toNat) rfl rfl, fw_ok T17 b2' (v := v1.toNat) rfl rfl, fw_ok T17 b2' (v := 2) rfl rfl, fw_ok T17 b2' (v := v2.toNat) rfl rfl, fw_ok T17 b2' (v := v3.toNat) rfl rfl,
      fw_ok T17 b2' (v := v4.toNat) rfl rfl, fw_ok T17 b2' (v := a.stackVec.toNat) rfl rfl, trivial⟩ ⟨got_base T17, trivial⟩ rfl trivial trivial ⟨rfl, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
  obtain ⟨b3, -, o3⟩ := b2'.leaf (ws' := doneW a pw p) (fs' := []) (f' := openFrame + 8) E (Nat.le_refl 16) T17 hl3 [(0, 0, 8), (0, 320, 344), (0, 5256, 5296)] (o := 0) (wo := doneO) (by sub_words) (fun _ h ↦ h) rfl (by decide +kernel)
  refine b3.span E (o := 5248) (by decide) hl3.2.2.1 (leaf_slot T17 hl3 5248 (by decide +kernel)) (leaf_ofr T17 hl3 5248 (.var 22) (n := 2) (by decide +kernel) rfl rfl) (wo := doneO) rfl (by decide +kernel) hr3
    fun s4 hpc4 b4 o4 hsv4 hr4 ↦ ?_
  rw [hl3.2.2.2] at hpc4
  have T18 : GotTmpl 16 S m0 t18 "free" [p, a.claims, BitVec.ofNat 64 a.rest.length, pw] [(p, 4656)] s4.data.dmem := .blk (e := (p, 4656)) (Nat.le_refl 16) E b4 (by decide) hN2.held (Nat.le_refl _) (by decide) rfl
  have hrl : (BitVec.ofNat 64 a.rest.length).toNat = a.rest.length := ofNat_wd (b4.get 168 rfl)
  refine b4.walk E (Nat.le_refl 16) T18 w18 hpc4 rfl rfl ⟨(hsv4 .r12 rfl).trans (tmpl_reg hl3 (r := .r12) (v := .lit 1) (by decide +kernel)), trivial⟩
    ⟨fw_ok T18 b4 (v := a.claims.toNat) rfl rfl, fw_ok T18 b4 (v := p.toNat) rfl (congrArg BitVec.toNat (BitVec.add_zero p)), fw_ok T18 b4 (v := a.rest.length) rfl hrl, fw_ok T18 b4 (v := a.rest.length) rfl hrl, fw_ok T18 b4 (v := pw.toNat) rfl rfl,
      fw_ok T18 b4 (v := 3) rfl rfl, trivial⟩ ⟨got_base T18, trivial⟩ rfl trivial trivial ⟨trivial, trivial⟩ hr4 ⟨fun s5 hl5 hr5 ↦ ?_, trivial⟩
  obtain ⟨b5, -, o5⟩ := b4.leaf (ws' := doneW a pw p) (fs' := []) (f' := openFrame) E (Nat.le_refl 16) T18 hl5 [] (o := 8) (wo := doneO) (fun _ h ↦ h) (fun _ h ↦ h) rfl (by decide +kernel)
  refine cont s5 _ _ hl5.2.2 b5 hN2 (c2.copied hl hbl ((Eqs.ofOwn ((o3.trans o4).trans o5) (.inr ⟨_, hN2.held, rfl, Nat.le_refl _⟩)).mono (show 4632 ≤ 4656 by decide))) (tmpl_reg hl5 (r := .r12) (v := .lit 1) (by decide +kernel)) ?_
    (tmpl_reg hl5 (r := .rbx) (v := .var 20) (by decide +kernel)) ⟨_, _, _, hl5.1.vregs .mm0 [.bin .xor .W64 (.lit 0) (.load 2 4632 8), .bin .xor .W64 (.lit 0) (.load 2 4640 8)] (by decide +kernel)⟩ hr5
  exact (((tmpl_reg hl5 (r := .r13) (v := .reg .r13) (by decide +kernel)).trans (hsv4 .r13 rfl)).trans (tmpl_reg hl3 (r := .r13) (v := .reg .r13) (by decide +kernel))).trans
    ((hsv2 .r13 rfl).trans (tmpl_reg hl1 (r := .r13) (v := .lit 4656) (by decide +kernel)))

end

#guard_axioms to_target
#guard_axioms to_claims

end

end ProverAsm.Whir.Open.Target
