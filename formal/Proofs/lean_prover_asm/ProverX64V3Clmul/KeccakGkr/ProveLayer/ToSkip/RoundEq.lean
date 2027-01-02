module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Head
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Polys
import ProverAsm.Heavy

/-!
# A skip round's table of `eq` (x86-64)

- `RoundRun`: what every place of skip round `i` has, whatever the round has allocated on top (`top`);
- `RoundRun.next`: the next place, from what a step keeps;
- `EqCut` (2983): the table of `eq` at the bit coordinates after the round's;
- `round_eq`: from the round's head (`2975`) to `EqCut`, or a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

/-- What a step of a round keeps of the frame. -/
abbrev roundR : List (Nat × Nat) := (1432, 1456) :: (312, 320) :: fldR ++ (344, 352) :: wordsRR ++ commonR

/-- The blocks at the head of round `i`. -/
def roundBlocks (a : LayerArgs) (P : Ptrs2) (i : Nat) : List Region :=
  (P.point, 24 * a.claim.point.length) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys

/-- **What every place of skip round `i` has**, before its challenge: the sums that the round starts from, and the blocks `top` that it allocated. -/
structure RoundRun [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (top : List Region) (sums : Array E) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop
    extends Common rt S a d i m0 lines P.toPtrs1 (top ++ roundBlocks a P i) x sp pf pv σc m where
  range : i < 4
  wordsR : WordsR a m0 P.toPtrs1 d x m.dmem
  field : PowerFieldAt m0 P.basis P.toField x.s m.dmem
  polysPtr : FW m0 m 344 P.polys.toNat
  polys : PolysAt a P.polys x.s m.dmem
  nSums : FW m0 m 312 (3 ^ (4 - i))
  sumsAt : ElemsAt m.dmem P.sums (3 ^ (4 - i)) fun j ↦ sums.getD j 0
  sumsOf : ProverAsm.Model.KeccakGkr.Layer.SkipInv (kappaOf x.s) a.claim.weights.toArray a.claim.point (4 - i) sums x.st
  pointVec : FW m0 m 1432 a.claim.point.length ∧ FW m0 m 1440 P.point.toNat ∧ FW m0 m 1448 i
  point : ElemsAt m.dmem P.point i fun j ↦ x.rs.getD j 0

/-- The bit coordinates after the round's. -/
def laterE (a : LayerArgs) (i : Nat) : List E := (a.claim.point.take 4).drop (i + 1)

/-- **The round's table of `eq`** (2983), at `u`. -/
structure EqCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (u : BitVec 64) (sums : Array E) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop extends RoundRun rt S a d i m0 lines P [(u, 24 * 2 ^ (3 - i))] sums x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  r15 : reg m .r15 = BitVec.ofNat 64 (i + 1)
  rbx : reg m .rbx = P.sums
  eqVec : FW m0 m 5312 (2 ^ (3 - i)) ∧ FW m0 m 5320 u.toNat ∧ FW m0 m 5328 (2 ^ (3 - i))
  eq : ElemsAt m.dmem u (2 ^ (3 - i)) fun j ↦ (eqTable (laterE a i)).getD j 0

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S d i : Nat} {a : LayerArgs} {m0 m m' : MachineData} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs2} {top top' : List Region} {sums : Array E} {x : LayerState} {sp : Sponge} {pf : List UInt8}
  {pv : VecHdr} {σc σ' : RtState}

theorem RoundHead.toRun (H : RoundHead rt S a d i m0 lines P sums x sp pf pv σc m) : RoundRun rt S a d i m0 lines P [] sums x sp pf pv σc m :=
  { toCommon := H.toCommon, range := H.range, wordsR := H.wordsR, field := H.field, polysPtr := H.polysPtr, polys := H.polys, nSums := H.nSums, sumsAt := H.sumsAt, sumsOf := H.sumsOf, pointVec := H.pointVec, point := H.point }

/-- **The next place of a round**: a step keeps the ranges `roundR` and the blocks of the round's head. -/
theorem RoundRun.next (H : RoundRun rt S a d i m0 lines P top sums x sp pf pv σc m) (hlen : i ≤ a.claim.point.length) (hr : LRun (a.call rt S m0) lines' (top' ++ roundBlocks a P i) sp pf pv σ' m') (hb : reg m' .rbp = rspOf m0 - 8#64)
    (hdf : m'.df = false) (hs : ProverAsm.Contract.Prove.Cut.Saved (ProverAsm.Contract.Bus.Rows.rbpSlots m0) m0 m'.dmem) (hd : Same (FrB m0 roundR) m.dmem m'.dmem) (hp : Same (BlB (roundBlocks a P i)) m.dmem m'.dmem) :
    RoundRun rt S a d i m0 lines' P top' sums x sp pf pv σ' m' := by
  have Xs : ∀ {R : List (Nat × Nat)}, subR R roundR = true → Same (FrB m0 R) m.dmem m'.dmem := fun h ↦ hd.mono fun _ hq ↦ hq.sub h
  have Bq : Same (BlB (polyBlocks P.toPtrs1 P.basis P.toField P.polys)) m.dmem m'.dmem := hp.mono fun q ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), hq⟩
  have Bp : Same (BlB P.toPtrs1.blocks) m.dmem m'.dmem := Bq.mono fun q ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)), hq⟩
  exact
    { toCommon := Common.next H.toCommon hr hb hdf hs (Xs (by decide)) Bp H.ground H.drive
      range := H.range
      wordsR := H.wordsR.congr (Xs (by decide)) Bp
      field := H.field.congr (Xs (by decide)) Bq (by simp [polyBlocks, fieldBlocks]) (by simp [polyBlocks, fieldBlocks])
      polysPtr := fwSame hd (by decide) H.polysPtr
      polys := fun j hj ↦ skipWordsSame Bq (H.polys j hj) fun t ht ↦ by rw [add_add_ofNat]; exact blB_of (n := 38400) (by simp [polyBlocks]) (by omega)
      nSums := fwSame hd (by decide) H.nSums
      sumsAt := elemsSame hp H.sumsAt fun t ht ↦ blB_of (n := 24 * 3 ^ (4 - i)) (by simp [roundBlocks]) ht
      sumsOf := H.sumsOf
      pointVec := ⟨fwSame hd (by decide) H.pointVec.1, fwSame hd (by decide) H.pointVec.2.1, fwSame hd (by decide) H.pointVec.2.2⟩
      point := elemsSame hp H.point fun t ht ↦ blB_of (n := 24 * a.claim.point.length) (by simp [roundBlocks]) (by omega) }

end

section
variable [Host] {rt : Runtime} {S Sc k d i T : Nat} {a : LayerArgs} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {sums : Array E} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}
  {st : MachineState}

/-- **From a round's head to its table of `eq`**, or a refused allocation. -/
theorem round_eq (hp : Placed Rows.layerCode k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc) (hSe : ∀ j ≤ 3, Fits (a.call rt S m0) (frameSize + stackFor j Sc))
    (hpc : st.pc = Host.addrOf (k + 2975)) (V : RoundHead rt S a d i m0 lines P sums x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2983) ∧ ∃ u lines' σ', EqCut rt S a d i m0 lines' P u sums x sp pf pv σ' st'.data) st := by
  have hl : a.claim.point.length = T + 1 := N.point
  have hT := N.low
  have hT' := N.high
  have hi := V.range
  have hx : (laterE a i).length = 3 - i := by unfold laterE; rw [List.length_drop, List.length_take, hl]; omega
  have H0 : AtL k (a.call rt S m0) lines (roundBlocks a P i) sp pf pv σc 2975 st := ⟨⟨V.rsp.trans (lf_eq (a.call rt S m0) 0), V.rbp, V.df, V.saved, V.run⟩, hpc⟩
  refine H0.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 2983)).toBitVec (known := [(.r15, .lit i), (.rdi, .ptr 0 5328)]) (walkOk.ex (List.all_eq_true.mp okre i (List.mem_range.mpr hi))) trivial trivial (fun _ _ _ _ h ↦ by cases h)
    ⟨V.r15, V.rdi.trans (lf_eq (a.call rt S m0) 5312), trivial⟩ trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H0 (ours0 rfl) (l := Field.MultilinearEqTable.entryLabel) (j := 2983) rfl rfl
  have hpt : (lS 576).eval (VEnv st.data (a.call rt S m0).dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 2983)).toBitVec) = a.pb.1 :=
    load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl (by have h : WordAt st.data.dmem (lf (a.call rt S m0).m0 560) 8 a.pb.1.toNat := V.words1.point; rw [lf_eq] at h; exact h)
  have rsi : reg s1.data .rsi = a.pb.1 + BitVec.ofNat 64 (24 * (i + 1)) := W1.reg (v := .bin .add .W64 (lS 576) (.lit (24 * (i + 1)))) (by simp [toRe]) (by rw [ev_bin, hpt, ev_lit, ProverX64V3Clmul.Trace.add_apply])
  obtain ⟨-, c2, c3, c4⟩ := H1.run.claim_vec he (b := a.pb) (xs := a.claim.point) (.inl ⟨rfl, rfl⟩)
  rw [hl] at c2 c4
  have hsub : ∀ q, InRange (a.pb.1 + BitVec.ofNat 64 (24 * (i + 1))) (24 * (laterE a i).length) q → ClB (a.call rt S m0) q := fun q hq ↦ c4 q (inRange_sub (p := a.pb.1) (o := 24 * (i + 1)) hq (by rw [hx]; omega))
  have hw : NoWrap (a.pb.1 + BitVec.ofNat 64 (24 * (i + 1))) (24 * (laterE a i).length) := by
    rw [hx]; unfold NoWrap at c2 ⊢
    rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have hfit : Fits (a.call rt S m0) (frameSize + stackFor (laterE a i).length Sc) := by rw [hx]; exact hSe _ (by omega)
  refine H1.eqTable heq hSc he W1.reach (i := 2982) call2982 (xs := laterE a i) (by rw [hx]; omega) hfit (o := 5328) (W1.reg (v := .ptr 0 5328) (by simp [toRe]) rfl) (by decide) (by decide) rsi
    (by rw [hx]; exact W1.reg (v := .lit (3 - i)) (by simp [toRe]) rfl) (H1.run.rs_area he H1.rsp H1.df hfit hw fun q hq ↦ clb_rs (hsub q hq)) ((he.clb_frame (o := 5328) (m := 24) (by decide) (by decide) hsub).imp_right fun h ↦ by omega) (fun j hj ↦ ?_)
    fun s2 σ2 l2 u H2 K2 w0 w8 w16 hE _ B2 _ ↦ .done _ (.inl ⟨H2.pc, u, l2, σ2, ?_⟩)
  · have hj' : j < 3 - i := hx ▸ hj
    have h := c3 (i + 1 + j) (by omega)
    have e : (laterE a i)[j] = a.claim.point[i + 1 + j]'(by omega) := by simp only [laterE, List.getElem_drop, List.getElem_take]
    rw [e, Prove.add_add_ofNat, show 24 * (i + 1) + 24 * j = 24 * (i + 1 + j) by omega]
    exact h
  rw [hx] at H2 w0 w16 hE
  have F : Same (FrB m0 roundR) st.data.dmem s2.data.dmem := Same.trans (LSt.sameFr (c := a.call rt S m0) rfl W1.lst (by show offR roundR [(0, 16)] = true; decide)) ((K2.ke []).same roundR)
  have B : BlSame (roundBlocks a P i) st.data.dmem s2.data.dmem := (W1.blocks he H0.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans B2
  have w : ∀ {o v : Nat}, WordAt s2.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 v → FW m0 s2.data o v := fun {o v} h ↦ by rw [← lf_eq (a.call rt S m0)] at h; exact h
  exact
    { toRoundRun := V.toRun.next (top' := [(u, 24 * 2 ^ (3 - i))]) (by omega) H2.run H2.rbp H2.df H2.saved F B.sm
      rsp := H2.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      r15 := (K2.regs .r15 rfl).trans (W1.reg (v := .lit (i + 1)) (by simp [toRe]) rfl)
      rbx := (K2.regs .rbx rfl).trans ((W1.reg (v := .reg .rbx) (by simp [toRe, same]) rfl).trans V.rbx)
      eqVec := ⟨w (o := 5312) w0, w (o := 5320) w8, w (o := 5328) w16⟩
      eq := fun j hj ↦ by
        show ElemAt _ _ ((eqTable (laterE a i)).getD j 0)
        rw [ProverAsm.Mle.eqTable_getD _ (by rw [hx]; exact hj)]
        exact elem_words.mpr (hE j hj) }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.RoundRun.next
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.round_eq
