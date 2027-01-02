module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Turn
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.BindStep
import ProverAsm.Bus.X64.LeafFill.Red
import ProverAsm.Heavy

/-!
# A skip round's polynomial is sent (x86-64)

- `FoldRun`: what every place of a skip round has after its challenge; `FoldRun.next`: the next place, from what a step keeps;
- `BoundCut` (3195): the challenge is drawn, the sums are not folded yet;
- `round_bind`: from the table of `eq` (2983) to `BoundCut`, or a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerAt_length)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverAsm.Model.KeccakGkr.Layer (ternary skipRound skipFold)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.Layer.Bind
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open Round (ShortIn nextSt at_succ at_sent at_ground bind_named)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

/-- The frame's ranges of `FoldRun`. -/
abbrev foldR : List (Nat × Nat) := (1432, 1456) :: fldR ++ (344, 352) :: wordsRR ++ commonR

/-- The ranges that `bind` leaves of a round's. -/
abbrev sentR : List (Nat × Nat) := (312, 320) :: (5312, 5336) :: fldR ++ [(344, 352), (8, 16), (640, 648), (1416, 1432), (992, 1000), (1648, 1664), (1000, 1008)] ++ commonR

/-- The blocks of `FoldRun`. -/
def stayBlocks (a : LayerArgs) (P : Ptrs2) : List Region := (P.point, 24 * a.claim.point.length) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys

/-- **What every place of skip round `i` has after its challenge**: the specification's state `x` after the round; `sums` are the ternary sums of the next round. -/
structure FoldRun [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (bl : List Region) (sums : Array E) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop
    extends Common rt S a d (i + 1) m0 lines P.toPtrs1 bl x sp pf pv σc m where
  range : i < 4
  wordsR : WordsR a m0 P.toPtrs1 d x m.dmem
  field : PowerFieldAt m0 P.basis P.toField x.s m.dmem
  polysPtr : FW m0 m 344 P.polys.toNat
  polys : PolysAt a P.polys x.s m.dmem
  sumsOf : ProverAsm.Model.KeccakGkr.Layer.SkipInv (kappaOf x.s) a.claim.weights.toArray a.claim.point (3 - i) sums x.st
  pointVec : FW m0 m 1432 a.claim.point.length ∧ FW m0 m 1440 P.point.toNat ∧ FW m0 m 1448 (i + 1)
  point : ElemsAt m.dmem P.point (i + 1) fun j ↦ x.rs.getD j 0

/-- **The round's challenge `ch` is drawn** (3195): the table of `eq` is at `u`, the sums of the round are still there. -/
structure BoundCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (u : BitVec 64) (sums : Array E) (ch : E) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop
    extends FoldRun rt S a d i m0 lines P ((P.point, 24 * a.claim.point.length) :: (u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys) (skipFold sums ch) x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  r15 : reg m .r15 = BitVec.ofNat 64 (i + 1)
  rbx : reg m .rbx = P.sums
  eqVec : FW m0 m 5312 (2 ^ (3 - i)) ∧ FW m0 m 5320 u.toNat
  nSums : FW m0 m 312 (3 ^ (4 - i))
  sumsAt : ElemsAt m.dmem P.sums (3 ^ (4 - i)) fun j ↦ sums.getD j 0
  challenge : ElemAt m.dmem (lf m0 49856) ch

/-- The round's sum `t` after `b` turns. -/
def tSum (later : List E) (sums : Array E) (t b : Nat) : E := sumRange b fun b ↦ (eqTable later).getD b 0 * sums.getD (t + 3 * ternary b) 0

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S d i : Nat} {a : LayerArgs} {m0 m m' : MachineData} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs2} {bl bl' : List Region} {sums : Array E} {x : LayerState} {sp : Sponge} {pf : List UInt8}
  {pv : VecHdr} {σc σ' : RtState}

/-- **The next place of a round after its challenge**: a step keeps the ranges `foldR` and the blocks `stayBlocks`. -/
theorem FoldRun.next (H : FoldRun rt S a d i m0 lines P bl sums x sp pf pv σc m) (hlen : i < a.claim.point.length) (hr : LRun (a.call rt S m0) lines' bl' sp pf pv σ' m') (hb : reg m' .rbp = rspOf m0 - 8#64) (hdf : m'.df = false)
    (hs : ProverAsm.Contract.Prove.Cut.Saved (ProverAsm.Contract.Bus.Rows.rbpSlots m0) m0 m'.dmem) (hd : Same (FrB m0 foldR) m.dmem m'.dmem) (hp : Same (BlB (stayBlocks a P)) m.dmem m'.dmem) : FoldRun rt S a d i m0 lines' P bl' sums x sp pf pv σ' m' := by
  have Xs : ∀ {R : List (Nat × Nat)}, subR R foldR = true → Same (FrB m0 R) m.dmem m'.dmem := fun h ↦ hd.mono fun _ hq ↦ hq.sub h
  have Bq : Same (BlB (polyBlocks P.toPtrs1 P.basis P.toField P.polys)) m.dmem m'.dmem := hp.mono fun q ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, hq⟩
  have Bp : Same (BlB P.toPtrs1.blocks) m.dmem m'.dmem := Bq.mono fun q ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)), hq⟩
  exact
    { toCommon := Common.next H.toCommon hr hb hdf hs (Xs (by decide)) Bp H.ground H.drive
      range := H.range
      wordsR := H.wordsR.congr (Xs (by decide)) Bp
      field := H.field.congr (Xs (by decide)) Bq (by simp [polyBlocks, fieldBlocks]) (by simp [polyBlocks, fieldBlocks])
      polysPtr := fwSame hd (by decide) H.polysPtr
      polys := fun j hj ↦ skipWordsSame Bq (H.polys j hj) fun t ht ↦ by rw [Prove.add_add_ofNat]; exact blB_of (n := 38400) (by simp [polyBlocks]) (by omega)
      sumsOf := H.sumsOf
      pointVec := ⟨fwSame hd (by decide) H.pointVec.1, fwSame hd (by decide) H.pointVec.2.1, fwSame hd (by decide) H.pointVec.2.2⟩
      point := elemsSame hp H.point fun t ht ↦ blB_of (n := 24 * a.claim.point.length) (by simp [stayBlocks]) (by omega) }

omit [Kraken.Labels] in
theorem tSum_succ (later : List E) (sums : Array E) (t b : Nat) : tSum later sums t (b + 1) = (eqTable later).getD b 0 * sums.getD (3 * ternary b + t) 0 + tSum later sums t b := by
  unfold tSum
  rw [ProverAsm.Model.KeccakGkr.Layer.sumRange_eq, ProverAsm.Model.KeccakGkr.Layer.sumRange_eq, Finset.sum_range_succ, add_comm, Nat.add_comm t]

omit [Kraken.Labels] in
/-- **The sums are the round's coefficients.** -/
theorem skipRound_tSum {later : List E} {n : Nat} (h : later.length = n) (sums : Array E) :
    skipRound later sums = [tSum later sums 0 (2 ^ n), tSum later sums 1 (2 ^ n) + tSum later sums 0 (2 ^ n) + tSum later sums 2 (2 ^ n), tSum later sums 2 (2 ^ n)] := by
  dsimp only [skipRound, tSum]
  rw [ProverAsm.Model.KeccakGkr.Layer.size_eqTable, h]
  rw [add_comm (sumRange (2 ^ n) fun b ↦ (eqTable later).getD b 0 * sums.getD (0 + 3 * ternary b) 0)]

omit [Kraken.Labels] in
/-- **The sums of round `i`** are the specification's round polynomial. -/
theorem round_coefs (hi : i < 4) (h : ProverAsm.Model.KeccakGkr.Layer.SkipInv (kappaOf x.s) a.claim.weights.toArray a.claim.point (4 - i) sums x.st) : skipRound (laterE a i) sums = packRound (kappaOf x.s) a.claim.weights.toArray x.st := by
  rw [show 4 - i = (3 - i) + 1 by omega] at h
  have := ProverAsm.Model.KeccakGkr.Layer.skipRound_eq h
  rwa [show 4 - (3 - i) = i + 1 by omega] at this

end

section
variable [Host] {rt : Runtime} {S Sb k d i T : Nat} {a : LayerArgs} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {u : BitVec 64} {sums : Array E} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}
  {st : MachineState}

/-- **The round's sums at the call of `bind`.** -/
theorem round_sums (hp : Placed Rows.layerCode k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (hpc : st.pc = Host.addrOf (k + 2983)) (V : EqCut rt S a d i m0 lines P u sums x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtCall k (a.call rt S m0) lines ((u, 24 * 2 ^ (3 - i)) :: roundBlocks a P i) sp pf pv σc bindLabel 3195 st' ∧ reg st'.data .rbx = P.sums ∧ reg st'.data .r15 = BitVec.ofNat 64 (i + 1) ∧
      reg st'.data .rdi = (a.call rt S m0).l + BitVec.ofNat 64 49872 ∧ reg st'.data .rsi = reg m0 .rsi ∧ reg st'.data .rdx = (a.call rt S m0).l + BitVec.ofNat 64 11472 ∧ reg st'.data .rcx = (a.call rt S m0).l + BitVec.ofNat 64 1904 ∧
      reg st'.data .r8 = (a.call rt S m0).l + BitVec.ofNat 64 1448 ∧ ElemsAt st'.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 11472) 3 (fun j ↦ (skipRound (laterE a i) sums).getD j 0) ∧
      Same (FrB m0 ((5312, 5336) :: roundR)) st.data.dmem st'.data.dmem ∧ BlSame ((u, 24 * 2 ^ (3 - i)) :: roundBlocks a P i) st.data.dmem st'.data.dmem) st := by
  have hi := V.range
  have hT := N.low
  have hl : a.claim.point.length = T + 1 := N.point
  have hx : (laterE a i).length = 3 - i := by unfold laterE; rw [List.length_drop, List.length_take, hl]; omega
  have H0 : AtL k (a.call rt S m0) lines ((u, 24 * 2 ^ (3 - i)) :: roundBlocks a P i) sp pf pv σc 2983 st := ⟨⟨V.rsp.trans (lf_eq (a.call rt S m0) 0), V.rbp, V.df, V.saved, V.run⟩, hpc⟩
  have w : ∀ {o v : Nat}, FW m0 st.data o v → WordAt st.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 v := fun {o v} h ↦ by rw [← lf_eq (a.call rt S m0)]; exact h
  refine (sums_run hp he hi (z := P.sums) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (by simp [roundBlocks])) (T := tSum (laterE a i) sums) H0 V.rbx V.eq V.sumsAt (w V.nSums) (w V.eqVec.2.1) (w V.eqVec.2.2) (fun _ _ ↦ (ProverAsm.Model.KeccakGkr.Layer.sumRange_eq _ _).trans (Finset.sum_range_zero _))
    fun b _ t _ ↦ tSum_succ _ _ _ _).bind fun s1 P1 ↦ ?_
  let l : List E := [0, 0, 0, 0, tSum (laterE a i) sums 0 (2 ^ (3 - i)), tSum (laterE a i) sums 1 (2 ^ (3 - i)), tSum (laterE a i) sums 2 (2 ^ (3 - i))]
  refine P1.at_.goW hp he [] (elV l) (known := [(.rax, .var 114)]) oktz trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) ⟨P1.rax, trivial⟩ trivial trivial ⟨P1.v0, P1.v1, P1.v2, P1.v3, trivial⟩ trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun s2 H2 W2 ↦ ?_, trivial⟩
  refine H2.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 3195)).toBitVec (known := []) oktc trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ .done _ ?_, trivial⟩
  have K2 := W2.kd (rs := [.r15]) (dr := [(0, 16), (48, 56), (11472, 11544)]) (D := fun _ ↦ False) rfl (by simp [toTz, same]) (by simp [toTz]) fun _ h ↦ heap0 rfl h
  have K := (P1.ke.mono (dr' := [(0, 16), (48, 56), (11472, 11544)]) (fun _ h ↦ h) (by simp) (fun _ h ↦ h) fun _ h ↦ h).tt K2
  have F : Same (FrB m0 ((5312, 5336) :: roundR)) st.data.dmem s3.data.dmem := Same.trans (K.same _) (LSt.sameFr (c := a.call rt S m0) rfl W3.lst (by decide))
  have B := (K.blk he H0.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩).trans (W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl)
  have ps : WordAt s2.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 608) 8 (reg m0 .rsi).toNat := by
    have := fwSame (K.same roundR) (by decide) V.words0.ps
    rw [lf_eq (a.call rt S m0)] at this
    exact this
  refine ⟨W3.call he H2 (ours0 rfl) rfl rfl, W3.sam (W2.sam P1.rbx (by simp [toTz, same])) (by simp [toTc, same]), W3.sam ((K.regs .r15 (by simp)).trans V.r15) (by simp [toTc, same]), W3.reg (v := .ptr 0 49872) (by simp [toTc]) rfl,
    W3.reg (v := lS 608) (by simp [toTc]) (load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl ps), W3.reg (v := .ptr 0 11472) (by simp [toTc]) rfl, W3.reg (v := .ptr 0 1904) (by simp [toTc]) rfl, W3.reg (v := .ptr 0 1448) (by simp [toTc]) rfl, ?_, F, B⟩
  have wd : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (o, v) ∈ tzW → v.eval (VEnv s1.data (a.call rt S m0).dc [] [] (elV l)) = y → o + 8 ≤ 74480 → 16 ≤ o → WordAt s3.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 o) 8 y.toNat := fun {o v y} h hy ho ho' ↦ by
    refine (W2.fw (o := o) (v := v) (List.mem_map_of_mem h) hy).of_agree fun t ht ↦ ?_
    rw [Prove.add_add_ofNat]
    exact W3.lst.frame _ (by omega) fun ab hab hin ↦ by obtain rfl := List.mem_singleton.mp hab; dsimp only at hin; omega
  rw [skipRound_tSum hx]
  intro j hj
  rw [Prove.add_add_ofNat]
  refine elem_frame.mpr ?_
  interval_cases j
  · exact ⟨wd (v := .var 112) (by simp [tzW]) rfl (by decide) (by decide), wd (v := joS (.var 113)) (by simp [tzW]) (ProverAsm.Bus.X64.LeafFill.joinS_eval _) (by decide) (by decide), wd (v := .var 114) (by simp [tzW]) rfl (by decide) (by decide)⟩
  · refine ⟨wd (v := xS (xS (.var 115) (.var 112)) (.var 118)) (by simp [tzW]) ?_ (by decide) (by decide), wd (v := xS (xS (.var 116) (.var 113)) (.var 119)) (by simp [tzW]) ?_ (by decide) (by decide), wd (v := xS (xS (.var 114) (.var 120)) (.var 117)) (by simp [tzW]) ?_ (by decide) (by decide)⟩
    · simp only [xS, ev_bin, xor_ap]; rfl
    · simp only [xS, ev_bin, xor_ap]; rfl
    · simp only [xS, ev_bin, xor_ap]
      show limb (toF (tSum _ _ 0 _)) 2 ^^^ limb (toF (tSum _ _ 2 _)) 2 ^^^ limb (toF (tSum _ _ 1 _)) 2 = limb (toF (tSum _ _ 1 _)) 2 ^^^ limb (toF (tSum _ _ 0 _)) 2 ^^^ limb (toF (tSum _ _ 2 _)) 2
      ac_rfl
  · exact ⟨wd (v := .var 118) (by simp [tzW]) rfl (by decide) (by decide), wd (v := .var 119) (by simp [tzW]) rfl (by decide) (by decide), wd (v := .var 120) (by simp [tzW]) rfl (by decide) (by decide)⟩

/-- **The round's polynomial is sent and its challenge drawn**, or a refused allocation of `bind`'s. -/
theorem round_bind (hbind : BindAt rt Sb) (hSb : Fits (a.call rt S m0) (bindStack Sb)) (hp : Placed Rows.layerCode k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (hF : ShortIn a) (hpc : st.pc = Host.addrOf (k + 2983))
    (V : EqCut rt S a d i m0 lines P u sums x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 3195) ∧ ∃ ch sp' pf' pv' σ', BoundCut rt S a d i m0 lines P u sums ch (nextSt x ch) sp' pf' pv' σ' st'.data) st := by
  have hi := V.range
  have hT := N.low
  have hT' := N.high
  have hl : a.claim.point.length = T + 1 := N.point
  refine (eventually_reaches (round_sums hp he N hpc V)).bind fun s1 ⟨⟨C, rbx, r15, rdi, rsi, rdx, rcx, r8, hcf, F, B⟩, hre⟩ ↦ ?_
  have hrs : x.rs.length = i := layerAt_length (by omega) V.drive
  have hlen : (skipRound (laterE a i) sums).length = 3 := rfl
  have hm : (P.point, 24 * a.claim.point.length) ∈ (u, 24 * 2 ^ (3 - i)) :: roundBlocks a P i := by simp [roundBlocks]
  have w : ∀ {o v : Nat}, FW m0 st.data o v → inR ((5312, 5336) :: roundR) o 8 = true → WordAt s1.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 v := fun {o v} h ho ↦ by rw [← lf_eq (a.call rt S m0)]; exact fwSame F ho h
  have pos : 0 < 24 * a.claim.point.length := by omega
  have hap : ∀ b ∈ (u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys, Apart b.1 b.2 P.point (24 * a.claim.point.length) := fun b hb ↦ by
    have h := C.run.blApart
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (List.pairwise_cons.mp h).1 (P.point, 24 * a.claim.point.length) (by simp [roundBlocks])
    · exact Or.symm ((List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 _ hb)
  have hsub : ∀ b ∈ (u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys, b ∈ (u, 24 * 2 ^ (3 - i)) :: roundBlocks a P i := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have hno : (P.point, 24 * a.claim.point.length) ∉ (u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys := fun hb ↦ by
    have := hap _ hb
    unfold Apart at this
    simp only at this
    omega
  have hpb : BytesAt s1.data.dmem P.point (x.rs.flatMap E.toBytes) := ProveLayer.elemsAt_bytes.mp (by rw [hrs]; exact els_keep B hm (fun t ht ↦ inRange_of_lt _ (by show t < 24 * a.claim.point.length; omega)) V.point)
  have hpl := at_sent V.drive
  refine C.run.bind (S := Sb) hbind hSb he C.rsp C.df C.pc (oo := 49872) (oc := 11472) (ov := 1904) (op := 1448) (cap := a.claim.point.length) rdi rsi rdx rcx r8 (by decide) (by decide) hlen (ProveLayer.elemsAt_bytes.mp (by rw [hlen]; exact hcf))
    (by omega) (by omega) hm ⟨w (o := 1432) V.pointVec.1 (by decide), ?_, ?_⟩ hpb V.ground (by have := hF.proof; omega) (bl' := (u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys) (.cons_cons _ (.cons _ (.refl _))) hno
    (fun st' h1 h2 ↦ .inr (.inl (stop_sub (mem_subs call3194 bind_named) hre C.pc h2 h1))) fun st' σ' pv' ch v sp2 pf2 h1 h2 hdr R2 L2 hbo hbv hw2 hb2 ↦ .done _ (.inl ?_)
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]; exact w (o := 1440) V.pointVec.2.1 (by decide)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat, hrs]; exact w (o := 1448) V.pointVec.2.2 (by decide)
  have H2 := C.back he h1 h2 L2 (fun q hq ↦ by
    rcases hq with ⟨b, hb, hin⟩ | hq
    · rcases List.mem_append.mp hb with hb | hb
      · exact ps_stk he C.run (.inl ⟨b, hb, hin⟩)
      · rw [List.mem_singleton.mp hb] at hin
        exact (C.run.block_off he hm hin).1
    · exact ps_stk he C.run (.inr hq)) R2
  rw [round_coefs hi V.sumsOf] at hdr
  obtain ⟨hd2, rfl⟩ := at_succ (by omega) V.drive hdr
  have B2 : BlSame ((u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys) s1.data.dmem st'.data.dmem := fun b hb q hq ↦ by
    have hoff := C.run.block_off he (hsub b hb) hq
    refine (L2.keep q ⟨C.run.blockKeep he (hsub b hb) hq, fun ⟨b', hb', hin⟩ ↦ ?_, fun h ↦ hoff.2.1 (.inl h)⟩).1
    rcases List.mem_append.mp hb' with hb' | hb'
    · exact hoff.2.1 (.inr ⟨b', List.mem_append_left _ (List.mem_append_left _ hb'), hin⟩)
    · rw [List.mem_singleton.mp hb'] at hin
      exact C.run.apart_byte (hsub b hb) hm (hap b hb) hq hin
  have B3 := (B.sub hsub).trans B2
  have Bq : Same (BlB (polyBlocks P.toPtrs1 P.basis P.toField P.polys)) st.data.dmem st'.data.dmem := BlSame.sm fun b hb ↦ B3 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have Bp : Same (BlB P.toPtrs1.blocks) st.data.dmem st'.data.dmem := Bq.mono fun q ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)), hq⟩
  have F2 : Same (FrB m0 sentR) st.data.dmem st'.data.dmem := Same.trans (F.mono fun _ h ↦ h.sub (by decide)) (LSt.sameFr (c := a.call rt S m0) rfl L2 (by decide))
  have Xs : ∀ {R : List (Nat × Nat)}, subR R sentR = true → Same (FrB m0 R) st.data.dmem st'.data.dmem := fun h ↦ F2.mono fun _ hq ↦ hq.sub h
  have e : ∀ {o v : Nat}, WordAt st'.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 v → FW m0 st'.data o v := fun {o v} h ↦ by rw [← lf_eq (a.call rt S m0)] at h; exact h
  have hl1 : (x.rs ++ [ch]).length = i + 1 := by simp [hrs]
  obtain ⟨p1, p2, p3⟩ := hw2
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat] at p2
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat, hrs] at p3
  have hinv := V.sumsOf
  rw [show 4 - i = (3 - i) + 1 by omega] at hinv
  refine ⟨H2.pc, ch, sp2, pf2, pv', σ', ?_⟩
  exact
    { toCommon := Common.next V.toCommon H2.run H2.rbp H2.df H2.saved (Xs (by decide)) Bp (at_ground hd2 hF.ground) hd2
      range := hi
      wordsR :=
        { packW := fwSame F2 (by decide) V.wordsR.packW
          limit := fwSame F2 (by decide) V.wordsR.limit
          point := V.wordsR.point.congr F2 (by decide) (by decide) (by decide)
          value := by rw [show lf m0 1888 = _ from lf_eq (a.call rt S m0) 1888]; exact ProveLayer.elemAt_bytes.mpr hbv
          kappa := V.wordsR.kappa.congr F2 (by decide) (by decide) (by decide)
          perPack := V.wordsR.perPack.congr Bp }
      field := V.field.congr (Xs (by decide)) Bq (by simp [polyBlocks, fieldBlocks]) (by simp [polyBlocks, fieldBlocks])
      polysPtr := fwSame F2 (by decide) V.polysPtr
      polys := fun j hj ↦ skipWordsSame Bq (V.polys j hj) fun t ht ↦ by rw [Prove.add_add_ofNat]; exact blB_of (n := 38400) (by simp [polyBlocks]) (by omega)
      sumsOf := ProverAsm.Model.KeccakGkr.Layer.skipInv_fold hinv ch
      pointVec := ⟨e (o := 1432) p1, e (o := 1440) p2, e (o := 1448) p3⟩
      point := by have := ProveLayer.elemsAt_bytes.mpr hb2; rwa [hl1] at this
      rsp := H2.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      r15 := (h2 .r15 rfl).trans r15
      rbx := (h2 .rbx rfl).trans rbx
      eqVec := ⟨fwSame F2 (by decide) V.eqVec.1, fwSame F2 (by decide) V.eqVec.2.1⟩
      nSums := fwSame F2 (by decide) V.nSums
      sumsAt := els_keep B3 (R := (P.sums, 24 * 3 ^ (4 - i))) (by simp) (fun t ht ↦ inRange_of_lt _ ht) V.sumsAt
      challenge := by rw [show lf m0 49856 = _ from lf_eq (a.call rt S m0) 49856]; exact ProveLayer.elemAt_bytes.mpr hbo }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.round_sums
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.round_bind
