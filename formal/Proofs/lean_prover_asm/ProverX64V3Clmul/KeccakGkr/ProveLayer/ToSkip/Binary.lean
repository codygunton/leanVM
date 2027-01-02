module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.BinaryPack
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Cuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldRun
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Keep
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldEq
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroAdd
import ProverAsm.Heavy

/-!
# `prove_layer` makes the binary points' sums (x86-64)

`binary_run`: from the field (`FieldCut`, `2036`) to the call of `malloc` before `2253` (`BinaryCut`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerView packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

/-- The `PowerField`'s words. -/
abbrev fldR : List (Nat × Nat) := [(1552, 1648)]

end

public section

/-- The `PowerField` where its words and its blocks stay. -/
theorem PowerFieldAt.congr {m0 : MachineData} {q e : BitVec 64} {s : E} {d d' : DataMem} {R : List Region} (h : PowerFieldAt m0 q e s d) (hd : Same (FrB m0 fldR) d d') (hp : Same (BlB R) d d') (hq : (q, 147456) ∈ R := by simp [fieldBlocks])
    (he : (e, 147456) ∈ R := by simp [fieldBlocks]) : PowerFieldAt m0 q e s d' := by
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, cap, ⟨e1, e2, e3, e4⟩, hb⟩ := h
  have W : ∀ {o v : Nat}, inR fldR o 8 = true → WordAt d (lf m0 o) 8 v → WordAt d' (lf m0 o) 8 v := fun h w ↦ fwSame hd h w
  refine ⟨⟨?_, ?_, ⟨f3.1, fun j hj ↦ ?_⟩, ?_, ⟨f5.1, fun j hj ↦ ?_⟩, f6, f7⟩, W (by decide) cap, ⟨W (by decide) e1, W (by decide) e2, W (by decide) e3, elemsSame hp e4 fun i hi ↦ ⟨_, he, inRange_of_lt _ (by show i < 147456; omega)⟩⟩, hb⟩
  · rw [show lf m0 1552 + 8#64 = lf m0 1560 from lf_add m0 1552 8] at f1 ⊢
    exact Round.usize_word (W (by decide) (Round.word_usize f1))
  · rw [show lf m0 1552 + 16#64 = lf m0 1568 from lf_add m0 1552 16] at f2 ⊢
    exact Round.usize_word (W (by decide) (Round.word_usize f2))
  · have := f3.2 j hj
    rw [show lf m0 1552 + 48#64 = lf m0 1600 from lf_add m0 1552 48, lf_add] at this ⊢
    exact W (by interval_cases j <;> decide) this
  · rw [show lf m0 1552 + 88#64 = lf m0 1640 from lf_add m0 1552 88] at f4 ⊢
    exact W (by decide) f4
  · refine (f5.2 j hj).of_agree fun t ht ↦ hp _ ⟨_, hq, ?_⟩
    rw [Prove.add_add_ofNat]
    exact inRange_of_lt _ (by show _ < 147456; omega)

/-- A word moved. -/
theorem word_move {d d' : DataMem} {p p' : BitVec 64} {v : Nat} (h : WordAt d p 8 v) (hm : ∀ t < 8, d'.get? (p' + BitVec.ofNat 64 t) = d.get? (p + BitVec.ofNat 64 t)) : WordAt d' p' 8 v := by
  have h1 : Arr 8 d p 1 fun _ ↦ v := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rwa [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero _]
  have := Arr.move (p' := p') h1 hm 0 (by decide)
  rwa [show p' + BitVec.ofNat 64 (8 * 0) = p' from BitVec.add_zero _] at this

theorem polys_size : BinOp.apply .add .W64 (BinOp.apply .mul .W64 1600#64 (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 1600#64 (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = 38400#64 := by decide +kernel

/-- An element moved. -/
theorem elem_move {d d' : DataMem} {p p' : BitVec 64} {x : E} (h : ElemAt d p x) (hm : ∀ t < 24, d'.get? (p' + BitVec.ofNat 64 t) = d.get? (p + BitVec.ofNat 64 t)) : ElemAt d' p' x := by
  obtain ⟨h0, h1, h2⟩ := elem_words.mp h
  refine elem_words.mpr ⟨word_move h0 fun t ht ↦ hm t (by omega), word_move h1 fun t ht ↦ ?_, word_move h2 fun t ht ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat, Prove.add_add_ofNat]; exact hm _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat, Prove.add_add_ofNat]; exact hm _ (by omega)

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {g h x : E} {l : Nat → List E} {PP : BitVec 64} {q : Nat}

/-- **The first `q` packs' sums are made**, after a run from `s`. -/
structure BiAt (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (g h x : E) (l : Nat → List E) (PP : BitVec 64) (s : MachineState) (j q : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc j st
  ke : Ke c [.r13, .r15] [(0, 16), (11472, 11856)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st
  rax : reg st.data .rax = BitVec.ofNat 64 q
  rcx : reg st.data .rcx = PP + BitVec.ofNat 64 (1128 * q)
  bv : BvAt st.data (toF g) (toF h)
  sums : ∀ i < q, ElemAt st.data.dmem (c.l + BitVec.ofNat 64 (11472 + 24 * i)) (g * polyEval (l i) x + h * polyEval (l (16 + i)) x)

/-- What the loop over the packs reads. -/
structure BiIn (c : LCall) (bl : List Region) (h x : E) (l : Nat → List E) (PP : BitVec 64) (s : MachineState) : Prop where
  mem : (PP, 36096) ∈ bl
  nw : NoWrap PP 36096
  len : ∀ q < 32, (l q).length = 47
  els : ∀ q < 32, ElemsAt s.data.dmem (PP + BitVec.ofNat 64 (1128 * q)) 47 fun i ↦ (l q).getD i 0
  w : ∀ p ∈ [(112, (toF h).c0), (120, (toF h).c1), (48, (toF x).c0), (56, (toF x).c1), (80, (toF x).c2), (88, (toF x).c0 ^^^ (toF x).c1), (176, (toF x).c0 ^^^ (toF x).c2), (184, (toF x).c1 ^^^ (toF x).c2)], WordAt s.data.dmem (c.l + BitVec.ofNat 64 p.1) 8 p.2.toNat

theorem bi_step (hp : Placed Rows.layerCode k) (he : LEntry c) (I : BiIn c bl h x l PP s) (R : LRun c lines bl sp' pf' pv σc s.data) (hq : q < 16) (P : BiAt k c lines bl sp' pf' pv σc g h x l PP s 2055 q st) :
    Eventually (step1 Host.exe) (BiAt k c lines bl sp' pf' pv σc g h x l PP s (if q = 15 then 2245 else 2055) (q + 1)) st := by
  have Bl := P.ke.blk he R (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have hin : ∀ i < 19176, InRange PP 36096 (PP + BitVec.ofNat 64 (1128 * q) + BitVec.ofNat 64 i) := fun i hi ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
  have N : NoWrap (PP + BitVec.ofNat 64 (1128 * q)) 19176 := by have := I.nw; unfold NoWrap at this ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have w : ∀ {o : Nat} {y : BitVec 64}, 16 ≤ o → o + 8 ≤ 11472 → WordAt s.data.dmem (c.l + BitVec.ofNat 64 o) 8 y.toNat → WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 y.toNat := fun h1 h2 h ↦ h.of_agree fun t ht ↦ by
    rw [Prove.add_add_ofNat]
    exact P.ke.lst.frame _ (by omega) fun ab hab hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl <;> dsimp only at hin <;> omega
  refine (pack_run (l0 := l q) (l1 := l (16 + q)) hp he hq (I.len q (by omega)) (I.len _ (by omega)) P.at_ P.rax P.rcx P.bv (w (by decide) (by decide) (I.w (112, (toF h).c0) (by simp))) (w (by decide) (by decide) (I.w (120, (toF h).c1) (by simp)))
    (fun p hp ↦ w ?_ ?_ (I.w p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))) N I.mem hin (els_keep Bl I.mem (fun i hi ↦ hin i (by omega)) (I.els q (by omega)))
    (els_keep Bl I.mem (fun i hi ↦ by rw [Prove.add_add_ofNat]; exact hin _ (by omega)) ?_)).mono fun st' ⟨H, K, a1, a2, b, e⟩ ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [Prove.add_add_ofNat, show 1128 * q + 18048 = 1128 * (16 + q) by omega]
    exact I.els _ (by omega)
  refine ⟨H, P.ke.tt (K.cover (by simp) fun ab hab ↦ ?_), a1, ?_, b, fun i hi ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl
    · exact ⟨(0, 16), by simp, by simp, by simp⟩
    · exact ⟨(11472, 11856), by simp, by dsimp only; omega, by dsimp only; omega⟩
  · rw [a2, Prove.add_add_ofNat]; rfl
  · by_cases h' : i = q
    · rw [h']; exact e
    · refine elemSame (X := fun a ↦ st'.data.dmem.get? a = st.data.dmem.get? a) (fun _ h ↦ h) (P.sums i (by omega)) fun t ht ↦ ?_
      rw [Prove.add_add_ofNat]
      exact K.lst.frame _ (by omega) fun ab hab hin ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl <;> dsimp only at hin <;> omega

theorem bi_loop (hp : Placed Rows.layerCode k) (he : LEntry c) (I : BiIn c bl h x l PP s) (R : LRun c lines bl sp' pf' pv σc s.data) : ∀ m q, m + 1 + q = 16 → ∀ st, BiAt k c lines bl sp' pf' pv σc g h x l PP s 2055 q st →
    Eventually (step1 Host.exe) (BiAt k c lines bl sp' pf' pv σc g h x l PP s 2245 16) st := by
  intro m
  induction m with
  | zero =>
    intro q hq st P
    obtain rfl : q = 15 := by omega
    exact bi_step hp he I R (by decide) P
  | succ m ih =>
    intro q hq st P
    refine (bi_step hp he I R (by omega) P).bind fun st' P ↦ ?_
    rw [ite_eq_right (by omega)] at P
    exact ih (q + 1) (by omega) st' P

end

theorem toF_one_add (h : E) : toF (1 + h) = ⟨(toF h).c0 ^^^ 1#64, (toF h).c1, (toF h).c2⟩ := by
  have e : ∀ t, lm (1 + h) t = lm 1 t ^^^ lm h t := fun t ↦ lm_add ..
  have a0 := e 0
  have a1 := e 1
  have a2 := e 2
  rw [show lm (1 : E) 0 = 1#64 from rfl, BitVec.xor_comm] at a0
  rw [show lm (1 : E) 1 = 0#64 from rfl, BitVec.zero_xor] at a1
  rw [show lm (1 : E) 2 = 0#64 from rfl, BitVec.zero_xor] at a2
  show (⟨(toF (1 + h)).c0, (toF (1 + h)).c1, (toF (1 + h)).c2⟩ : F192) = _
  rw [show (toF (1 + h)).c0 = _ from a0, show (toF (1 + h)).c1 = _ from a1, show (toF (1 + h)).c2 = _ from a2]
  rfl

section
variable [Host] {k S Sl : Nat} {rt : Runtime} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs1} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {Q e : BitVec 64}

/-- **The start of the loop over the packs.** -/
theorem bi_head (hp : Placed Rows.layerCode k) (he : LEntry (a.call rt S m0)) (hlen : 4 < a.claim.point.length) (H : AtL k (a.call rt S m0) lines (fieldBlocks P Q e) sp pf pv σc 2036 st) (F : FieldCut rt S a d m0 lines P Q e x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Ke (a.call rt S m0) [.r13] [(0, 16), (112, 128)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' ∧ reg st'.data .r15 = a.pb.1 + 96#64 ∧
      BiIn (a.call rt S m0) (fieldBlocks P Q e) (a.claim.point.getD 4 0) x.s (fun q ↦ ((perPackOf a d).getD q #[]).toList) P.perPack st' ∧
      BiAt k (a.call rt S m0) lines (fieldBlocks P Q e) sp pf pv σc (1 + a.claim.point.getD 4 0) (a.claim.point.getD 4 0) x.s (fun q ↦ ((perPackOf a d).getD q #[]).toList) P.perPack st' 2055 0 st') st := by
  obtain ⟨-, c2, c3, c4⟩ := H.run.claim_vec he (b := a.pb) (xs := a.claim.point) (.inl ⟨rfl, rfl⟩)
  have hN : NoWrap (a.pb.1 + BitVec.ofNat 64 96) 24 := by unfold NoWrap at c2 ⊢; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have hr := H.run.clb_reg he (by decide) hN fun q hq ↦ c4 q (inRange_sub hq (by omega))
  have hh : ElemAt st.data.dmem (a.pb.1 + BitVec.ofNat 64 96) (a.claim.point.getD 4 0) := by
    have := c3 4 hlen
    rw [show a.claim.point.getD 4 0 = a.claim.point[4] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl]
    exact elem_words.mpr this
  obtain ⟨t1, t2, t3, t4⟩ := H.run.tab he
  generalize a.claim.point.getD 4 0 = h at hh ⊢
  refine H.goW hp he [(a.pb.1 + BitVec.ofNat 64 96, 24), (addrOf ".LCPI228_3", 16)] (fun _ ↦ 0) (known := []) okbh ⟨rfl, rfl, trivial⟩ rfl ⟨hr, t1, trivial⟩ (ap_ro (by simp; omega)) trivial ⟨?_, ?_, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
    ⟨frAl_ok he, al_ok (r := 1) rfl t4, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ .done _ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.1]
    exact t2
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.2]
    exact t3
  · show reg st.data .r15 = a.pb.1 + 96#64 + BitVec.ofInt 64 (-96)
    rw [F.r15, show BitVec.ofInt 64 (-96) = -96#64 from rfl]
    bv_omega
  · exact (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm
  generalize hE : VEnv st.data (a.call rt S m0).dc [(a.pb.1 + BitVec.ofNat 64 96, 24), (addrOf ".LCPI228_3", 16)] [1, 2] (fun _ ↦ 0) = E1 at W1
  obtain ⟨g0, g1, g2⟩ := elem_words.mp hh
  have v0 : (hL 0).eval E1 = (toF h).c0 := by rw [← hE]; exact load_ap (b := a.pb.1 + BitVec.ofNat 64 96) (sz := 24) rfl (by rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact g0)
  have v1 : (hL 1).eval E1 = (toF h).c1 := by rw [← hE]; exact load_ap (b := a.pb.1 + BitVec.ofNat 64 96) (sz := 24) rfl g1
  have v2 : (hL 2).eval E1 = (toF h).c2 := by rw [← hE]; exact load_ap (b := a.pb.1 + BitVec.ofNat 64 96) (sz := 24) rfl g2
  have K1 : Ke (a.call rt S m0) [.r13] [(0, 16), (112, 128)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st1 := by subst hE; exact W1.kd (rs := [.r13]) rfl (by simp [toBh, same]) (by simp [toBh]) fun _ h ↦ heap0 rfl h
  have rr : E1.regs .r15 = a.pb.1 := by rw [← hE]; exact F.r15
  have l616 : (lS 616).eval E1 = P.perPack := by rw [← hE]; exact load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl (by rw [← lf_eq (a.call rt S m0) 600]; exact F.words0.perPack)
  have l := fun (r : RegMm) (ls : List Sym) h ↦ W1.lanes (T := toBh) (rg := []) rfl (r := r) (ls := ls) h
  have a1 := l .mm1 [gL 0, gL 1] (by simp [bhV])
  have a2 := l .mm2 [gL 2, xS (gL 0) (gL 1)] (by simp [bhV])
  have a3 := l .mm3 [hL 2, xS (hL 0) (hL 1)] (by simp [bhV])
  have a4 := l .mm4 [xS (gL 2) (gL 0), xS (gL 2) (gL 1)] (by simp [bhV])
  have a5 := l .mm5 [xS (hL 2) (hL 0), xS (hL 2) (hL 1)] (by simp [bhV])
  have u0 : (gL 0).eval E1 = (toF (1 + h)).c0 := by rw [toF_one_add]; show (xS (hL 0) (.lit 1)).eval E1 = _; rw [xS, ev_bin, xor_ap, v0]; rfl
  have u1 : (gL 1).eval E1 = (toF (1 + h)).c1 := by rw [toF_one_add]; exact v1
  have u2 : (gL 2).eval E1 = (toF (1 + h)).c2 := by rw [toF_one_add]; exact v2
  simp only [List.map_cons, List.map_nil, xS, ev_bin, xor_ap, v0, v1, v2, u0, u1, u2] at a1 a2 a3 a4 a5
  have F1 := K1.same (pointR ++ commonR)
  have hk := F.wordsV.point.1.congr F1 (by decide)
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hk
  have w : ∀ {o : Nat} {y : BitVec 64}, WordAt st1.data.dmem (lf m0 o) 8 y.toNat → WordAt st1.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 y.toNat := fun {o y} h ↦ by rw [← lf_eq (a.call rt S m0)]; exact h
  have w' : ∀ {o : Nat} {y : BitVec 64}, WordAt st1.data.dmem (lf m0 o + 8#64) 8 y.toNat → WordAt st1.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 8 + 16)) 8 y.toNat := fun {o y} h ↦ w (by rw [← lf_add]; exact h)
  have hm : (P.perPack, 36096) ∈ fieldBlocks P Q e := by simp [fieldBlocks, Ptrs1.blocks]
  have Bl := K1.blk he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  refine ⟨K1, W1.reg (v := .bin .add .W64 (.lit 96) (.reg .r15)) (by simp [toBh]) ?_, ⟨hm, (H1.run.block_reg he hm).2.2.1, fun q hq ↦ ?_, fun q hq ↦ ?_, fun p hp ↦ ?_⟩,
    ⟨H1, Ke.start he H1 _ (by simp), W1.reg (v := .lit 0) (by simp [toBh]) rfl, (W1.reg (v := lS 616) (by simp [toBh]) l616).trans (BitVec.add_zero _).symm, ⟨a1, a2, a3, ?_, ?_, l .mm15 tabS (by simp [bhV])⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩
  · rw [ev_bin, ev_lit, ev_reg, rr, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm]
  · rw [Array.length_toList]
    exact ProverAsm.Model.KeccakGkr.Layer.size_packProducts_getD _ _ _ hq
  · refine els_keep Bl hm (fun i hi ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)) fun i hi ↦ ?_
    have := F.wordsV.perPack q hq i hi
    dsimp only at this ⊢
    rwa [show (((perPackOf a d).getD q #[]).toList).getD i 0 = ((perPackOf a d).getD q #[]).getD i 0 by rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem? (xs := (perPackOf a d).getD q #[])]]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact W1.fw (o := 112) (v := hL 0) (by simp [toBh]) v0 (by rw [← hE]; rfl)
    · exact W1.fw (o := 120) (v := hL 1) (by simp [toBh]) v1 (by rw [← hE]; rfl)
    · exact w (o := 32) s0
    · exact w' (o := 32) s1
    · exact w (o := 64) s2
    · exact w' (o := 64) s3
    · exact w (o := 160) s4
    · exact w' (o := 160) s5
  · rw [BitVec.xor_comm (toF (1 + h)).c0, BitVec.xor_comm (toF (1 + h)).c1]; exact a4
  · rw [BitVec.xor_comm (toF h).c0, BitVec.xor_comm (toF h).c1]; exact a5

/-- **The binary points' sums.** -/
theorem binary_run (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (hlen : 4 < a.claim.point.length) (hpc : st.pc = Host.addrOf (k + 2036)) (F : FieldCut rt S a d m0 lines P Q e x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! "malloc" ∧ retOf st'.data = Host.addrOf (k + 2253) ∧ BinaryCut rt S a d m0 lines P Q e x sp pf pv σc st'.data) st := by
  have H0 : AtL k (a.call rt S m0) lines (fieldBlocks P Q e) sp pf pv σc 2036 st := ⟨⟨F.rsp.trans (lf_eq (a.call rt S m0) 0), F.rbp, F.df, F.saved, F.run⟩, hpc⟩
  refine (bi_head hp he hlen H0 F).bind fun st1 ⟨K1, r15, I, P1⟩ ↦ ?_
  have R1 := P1.at_.run
  refine (bi_loop hp he I R1 15 0 (by decide) st1 P1).bind fun st2 P2 ↦ ?_
  have H2 := P2.at_
  have hl := he.l_ok
  have g := H2.got he (f := "memcpy") (by decide)
  refine H2.go hp he [(gotAddr "memcpy", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 2249)).toBitVec (known := []) okbm ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "memcpy" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  have H3 := W3.call he H2 (ours0 rfl) (l := "memcpy") (j := 2249) rfl rfl
  have m3 := fr_map he H3.run (o := 11472) (n := 384) (by decide)
  refine H3.memcpy L he (.refl _) (p := (a.call rt S m0).l + BitVec.ofNat 64 4944) (a := (a.call rt S m0).l + BitVec.ofNat 64 11472) (n := 384) (W3.reg (v := .ptr 0 4944) (by simp [toBm]) rfl) (W3.reg (v := .ptr 0 11472) (by simp [toBm]) rfl)
    (by rw [W3.reg (r := .rdx) (v := .lit 384) (by simp [toBm]) rfl]; rfl) (by decide) (fr_nw he (by decide)) m3 (fr_nw he (by decide)) (by unfold Apart; rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    (dr := [(0, 16), (4944, 5328)]) (fr_dst (by decide) (by decide) (by simp)) (List.mem_cons_self ..) fun st4 H4 K4 B4 _ ↦ ?_
  have K34 := W3.andThen rfl (rs := [.r13, .r15]) (by simp [toBm, same]) ((K4.ke [.r13, .r15]).dropFr he (by decide))
  have gm := H4.got he (f := "malloc") (by decide)
  refine H4.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 2253)).toBitVec (known := []) okbn ⟨rfl, trivial⟩ ⟨gm.1, trivial⟩ (ap_ro (by simp)) trivial ⟨gm.2, trivial⟩ trivial ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st5 W5 _ ↦ .done _ ?_, trivial⟩
  have H5 := W5.call he H4 (ours0 rfl) (l := "malloc") (j := 2253) rfl rfl
  have X1 := K1.same (fldR ++ wordsVR ++ commonR)
  have X2 := P2.ke.same (fldR ++ wordsVR ++ commonR)
  have X3 := K34.same (fldR ++ wordsVR ++ commonR)
  have X5 := LSt.sameFr (c := a.call rt S m0) (R := fldR ++ wordsVR ++ commonR) rfl W5.lst (by decide)
  have X : Same (FrB m0 (fldR ++ wordsVR ++ commonR)) st.data.dmem st5.data.dmem := Same.trans X1 (Same.trans X2 (Same.trans X3 X5))
  have Bl : BlSame (fieldBlocks P Q e) st.data.dmem st5.data.dmem := (K1.blk he H0.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩).trans ((P2.ke.blk he R1 (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩).trans
    ((K34.blk he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩).trans (W5.blocks he H4.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl)))
  have Bp : BlSame P.blocks st.data.dmem st5.data.dmem := fun b hb ↦ Bl b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have r13 : reg st4.data .r13 = 1600#64 := (K34.regs .r13 (by simp)).trans ((P2.ke.regs .r13 (by simp)).trans ((K1.regs .r13 (by simp)).trans F.r13))
  have r15' : reg st4.data .r15 = a.pb.1 + 96#64 := (K34.regs .r15 (by simp)).trans ((P2.ke.regs .r15 (by simp)).trans r15)
  refine ⟨H5.pc, H5.ret, ?_⟩
  exact
    { toCommon := Common.next F.toCommon H5.run H5.rbp H5.df H5.saved (X.mono fun _ h ↦ h.sub (by decide)) Bp.sm F.ground F.drive
      rsp := by
        refine H5.rsp.trans ?_
        show _ = lf (a.call rt S m0).m0 0 - _
        rw [lf_eq]
        show _ + 8#64 = _ + 16#64 - 8#64
        bv_omega
      rdi := W5.reg (r := .rdi) (v := .bin .add .W64 (.bin .mul .W64 (.reg .r13) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.reg .r13) (.lit 8)) (.lit 2))) (by simp [toBn]) (by rw [ev_bin, ev_bin, ev_bin, ev_bin, ev_reg, env_reg, r13]; exact polys_size)
      r13 := W5.sam r13 (by simp [toBn, same])
      r15 := W5.sam r15' (by simp [toBn, same])
      wordsV := F.wordsV.congr (X.mono fun _ h ↦ h.sub (by decide)) Bp.sm
      field := F.field.congr (X.mono fun _ h ↦ h.sub (by decide)) Bl.sm
      binary := fun i hi ↦ by
        have e1 := P2.sums i hi
        have m2 : ∀ t < 384, st5.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 4944 + BitVec.ofNat 64 t) = st2.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 11472 + BitVec.ofNat 64 t) := fun t ht ↦ by
          have h1 : st5.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 4944 + BitVec.ofNat 64 t) = st4.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 4944 + BitVec.ofNat 64 t) := by
            rw [Prove.add_add_ofNat]
            exact W5.lst.frame _ (by omega) fun ab hab hin ↦ by obtain rfl := List.mem_singleton.mp hab; dsimp only at hin; omega
          have h3 : st3.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 11472 + BitVec.ofNat 64 t) = st2.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 11472 + BitVec.ofNat 64 t) := by
            rw [Prove.add_add_ofNat]
            exact W3.lst.frame _ (by omega) fun ab hab hin ↦ by obtain rfl := List.mem_singleton.mp hab; dsimp only at hin; omega
          exact h1.trans ((copy_get B4 m3 ht).trans h3)
        have ev : (ProverAsm.Model.KeccakGkr.Layer.binarySums a.claim (perPackOf a d) x.s).getD i 0 = (1 + a.claim.point.getD 4 0) * polyEval ((perPackOf a d).getD i #[]).toList x.s + a.claim.point.getD 4 0 * polyEval ((perPackOf a d).getD (16 + i) #[]).toList x.s := by
          unfold ProverAsm.Model.KeccakGkr.Layer.binarySums
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (show i < ProverAsm.Model.KeccakGkr.Layer.groupPacks from hi)]
          rfl
        dsimp only
        rw [ev, show lf m0 4928 = (a.call rt S m0).l + BitVec.ofNat 64 4944 from lf_eq (a.call rt S m0) 4928]
        refine elem_move e1 fun t ht ↦ ?_
        have := m2 (24 * i + t) (by omega)
        simp only [Prove.add_add_ofNat, Nat.add_assoc] at this ⊢
        exact this }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.binary_run
