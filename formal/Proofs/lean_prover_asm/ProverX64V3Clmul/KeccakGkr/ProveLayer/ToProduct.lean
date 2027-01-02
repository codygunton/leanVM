module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Coef
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Sends

/-!
# `prove_layer`: from the packs' coefficients to the product polynomial sent (x86-64)

`product_run`: from `At959`, the coefficients `G` per pack in a block, to `At1239`: the product polynomial is in the frame and in the transcript.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

/-- The frame's words that `ProductCut` states, by their offsets from the frame's base. -/
def W1239 [Kraken.Labels] (c : LCall) (P : Nat) (rounds pp : BitVec 64) : List (Nat × BitVec 64) :=
  [(576, c.pb.1), (1984, c.out), (608, c.ps), (616, pp), (1088, c.wb.1), (336, 1600#64), (1104, 2#64), (1112, rounds), (40, c.X.it), (168, BitVec.ofNat 64 (P + 1)), (400, c.wit), (1128, c.wit), (368, 12#64), (1408, BitVec.ofNat 64 (P + 4)),
    (1840, c.scr), (1120, 2#64), (1072, BitVec.ofNat 64 (P - 4)), (1888, c.pb.1 + 120#64), (656, 9223372036854775680#64)]

/-- The packs' coefficients `G` from `pp`. -/
def PerPack (pp : BitVec 64) (G : Nat → Nat → E) (dm : DataMem) : Prop := ∀ q < 32, EsF dm (pp + BitVec.ofNat 64 (1128 * q)) 47 (G q)

/-- The weight of a pack. -/
def packW (c : LCall) : Nat → E := ProverAsm.Mle.eqWeight (c.cl.point.take 5)

/-- **At `959`**. -/
structure At959 [Host] (k : Nat) (c : LCall) (P d : Nat) (rounds pp : BitVec 64) (G : Nat → Nat → E) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines [(pp, 36096), (rounds, 16)] c.sp c.pf c.h.proof σc 959 st
  words : FWs c st.data.dmem (W1239 c P rounds pp)
  r15 : reg st.data .r15 = c.ps
  rounds : RoundsAt d st.data.dmem rounds
  perPack : PerPack pp G st.data.dmem

/-- **At `1239`**, the state of `ProductCut`. -/
structure At1239 [Host] (k : Nat) (c : LCall) (P d : Nat) (rounds pp W : BitVec 64) (G : Nat → Nat → E) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines [(W, 768), (pp, 36096), (rounds, 16)] sp' pf' pv σc 1239 st
  words : FWs c st.data.dmem (W1239 c P rounds pp)
  r14 : reg st.data .r14 = W
  r15 : reg st.data .r15 = c.ps
  rounds : RoundsAt d st.data.dmem rounds
  perPack : PerPack pp G st.data.dmem
  product : EsF st.data.dmem (c.l + BitVec.ofNat 64 3816) 47 fun j ↦ cfF (packW c) G j 32

end

public section

theorem PerPack.same {bl : List Region} {pp : BitVec 64} {G : Nat → Nat → E} {d d' : DataMem} (h : PerPack pp G d) (hB : BlSame bl d d') (hb : (pp, 36096) ∈ bl) : PerPack pp G d' := fun q hq ↦ (h q hq).agree fun j hj ↦ by
  rw [Prove.add_add_ofNat]
  exact hB _ hb _ (inRange_of_lt _ (by show _ < 36096; omega))

variable [Host] {k kf S Sa : Nat} {c : LCall} {P d : Nat} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st : MachineState} {rounds pp : BitVec 64} {G : Nat → Nat → E} {sp2 : Sponge} {pf2 : List UInt8}

/-- **The product polynomial**, from the packs' coefficients. -/
theorem product_run (hp : Placed Rows.layerCode k) (hpf : Placed Field.MultilinearFillEqDoubling.code kf) (L : Lib c S) (hS : Fits c 152) (hadd : AddScalarAt c.rt Sa) (hSi : Fits c (addScalarStack Sa)) (he : LEntry c) (N : Nums c P d)
    (hg : c.sp.ground = none) (hl : c.pf.length + 1128 < 2 ^ 61) (hd : drive (Script.sendList ((List.range 47).map fun j ↦ cfF (packW c) G j 32)) c.sp c.pf = some ((), sp2, pf2)) (Q : At959 k c P d rounds pp G lines σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ W pv' σ', At1239 k c P d rounds pp W G sp2 pf2 pv' lines σ' st') st := by
  refine bindR (packs_run hp hpf L hS he N Q.at_ (ws := (W1239 c P rounds pp).tail) Q.words (by rfl)) fun st1 ⟨W, σ1, H1, a14, a15, hw, f1, B1⟩ _ ↦ ?_
  have hm : (pp, 36096) ∈ [(pp, 36096), (rounds, 16)] := List.mem_cons_self ..
  have hm' : (pp, 36096) ∈ [(W, 768), (pp, 36096), (rounds, 16)] := List.mem_cons_of_mem _ hm
  have hr : (rounds, 16) ∈ [(W, 768), (pp, 36096), (rounds, 16)] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have P1 := Q.perPack.same B1 hm
  refine bindR ((coef_run hp he H1 (List.mem_cons_self ..) hm' ⟨hw, P1⟩ a14 (f1.sub fun p h ↦ by obtain rfl := List.mem_singleton.mp h; simp [W1239])).mono fun _ h ↦ .inl h) fun st2 ⟨H2, K2, E2⟩ _ ↦ ?_
  have B2 := K2.blk he H1.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have f2 : FWs c st2.data.dmem (W1239 c P rounds pp) := K2.fw f1
  refine bindR (sends_run hp L hadd hSi he H2 hg hl E2 hd ((K2.regs .r15 (by simp)).trans (a15.trans Q.r15))) fun st3 ⟨pv3, σ3, H3, b15, b14, B3, E3, fr⟩ _ ↦ .done _ (.inl ⟨W, pv3, σ3, H3, fun p hp ↦ ?_, b14.trans ((K2.regs .r14 (by simp)).trans a14), b15,
    ((Q.rounds.same B1 (List.mem_cons_of_mem _ (List.mem_singleton_self _))).same B2 hr).same B3 hr, (P1.same B2 hm').same B3 hm', E3⟩)
  have hb : ((W1239 c P rounds pp).all fun p ↦ decide (16 ≤ p.1) && decide (p.1 + 8 ≤ 3816)) = true := by rfl
  have := List.all_eq_true.mp hb p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine (f2 p hp).of_agree fun i hi ↦ ?_
  rw [Prove.add_add_ofNat]
  exact fr _ (by omega) (by omega) (.inl (by omega))

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.product_run
