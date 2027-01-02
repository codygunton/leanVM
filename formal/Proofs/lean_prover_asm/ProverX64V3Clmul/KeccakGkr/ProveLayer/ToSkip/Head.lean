module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.HeadWalks
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Sums
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Value
import ProverAsm.Heavy

/-!
# The head of the first skip round of `prove_layer` (x86-64)

`sums_to_head`: from the ternary points' sums (`2952`) to `RoundHead 0` (`2975`), or a refused allocation. The next claim's point gets its block, still without a coordinate.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

public section

/-- **Before the first round** the state is that of the layer's masks at the claim's point, and there is no challenge. -/
theorem at_zero {a : LayerArgs} {d : Nat} {x : LayerState} {sp : Sponge} {pf : List UInt8} (h : drive (a.at_ d 0) a.sponge a.proof = some (x, sp, pf)) :
    x.rs = [] ∧ x.st = packStart (layerMasks a.word (packLog a.steps) (11 - d)) (keccakInstanceWeights x.s) a.claim.point := by
  simp only [LayerArgs.at_, layerAt, drive_bind] at h
  obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, sp2, pf2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨y, sp3, pf3⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  cases h3
  exact ⟨rfl, rfl⟩

section
variable [Host] {rt : Runtime} {S Sl k d T : Nat} {a : LayerArgs} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs1} {Q e p Z : BitVec 64} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}
  {st : MachineState}

/-- **From the ternary points' sums to the first skip round**, or a refused allocation. -/
theorem sums_to_head (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d)
    (hb : 5 ≤ packLog a.steps ∧ ProverAsm.Model.KeccakGkr.Layer.BlocksHold (layerView a.witness) d (packLog a.steps) (layerMasks a.word (packLog a.steps) (11 - d)))
    (hlen : a.claim.point.length = packLog a.steps + 1) (hpc : st.pc = Host.addrOf (k + 2952)) (V : SumsCut rt S a d m0 lines P Q e p Z x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2975) ∧ ∃ q σ', RoundHead rt S a d 0 m0 lines ⟨P, Q, e, p, Z, q⟩
      (ProverAsm.Model.KeccakGkr.Layer.skipSums (layerView a.witness) d a.claim x.s (ProverAsm.Model.KeccakGkr.Layer.binarySums a.claim (perPackOf a d) x.s)) x sp pf pv σ' st'.data ∧ q.toNat % 8 = 0) st := by
  have hl : a.claim.point.length = T + 1 := N.point
  have hT : T ≤ 51 := N.high
  set n := a.claim.point.length with hn
  have H0 : AtL k (a.call rt S m0) lines ((Z, 1944) :: polyBlocks P Q e p) sp pf pv σc 2952 st := ⟨⟨V.rsp.trans (lf_eq (a.call rt S m0) 0), V.rbp, V.df, V.saved, V.run⟩, hpc⟩
  have ld : ∀ {o : Nat} {vs : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {rt' : BitVec 64} {y : BitVec 64}, WordAt st.data.dmem (lf m0 o) 8 y.toNat → (lS (o + 16)).eval (VEnv st.data (a.call rt S m0).dc rs ro vs rt') = y :=
    fun h ↦ load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl (by rw [← lf_eq (a.call rt S m0)]; exact h)
  have w152 : WordAt st.data.dmem (lf m0 152) 8 (BitVec.ofNat 64 n).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact V.words1.nPoint
  have gm := H0.got he (f := "malloc") (by decide)
  refine H0.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 2958)).toBitVec (known := []) okha ⟨rfl, trivial⟩ ⟨gm.1, trivial⟩ (ap_ro (by simp)) trivial ⟨gm.2, trivial⟩ trivial ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H0 (ours0 rfl) (l := "malloc") (j := 2958) rfl rfl
  have rdi1 : reg s1.data .rdi = BitVec.ofNat 64 (24 * n) := W1.reg (r := .rdi) (v := .bin .add .W64 (.bin .mul .W64 (lS 168) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (lS 168) (.lit 8)) (.lit 2))) (by simp [toHa]) (by
    rw [ev_bin, ev_bin, ev_bin, ev_bin, ld w152, ev_lit, ev_lit, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
    exact congrArg _ (by omega))
  refine H1.mallocA L hp he W1.reach (i := 2957) (n := 24 * n) (by rw [rdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega) call2957 (by decide) okhr fun s2 σ2 H2 hne K2 _ B2 _ hal ↦ ?_
  generalize hg : reg s2.data .rax = q at H2 hne hal
  have K12 := W1.andThen rfl (rs := []) (by simp) (K2.ke [])
  have F2 := K12.same sumsR
  have B12 := (W1.blocks he H0.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans B2
  refine H2.goW hp he [] (fun _ ↦ 0) (known := []) okhb trivial rfl trivial (ap_ro (by simp)) trivial trivial trivial trivial trivial (nn_rax (by rw [hg]; exact hne)) ⟨ours0 rfl, trivial⟩ ⟨fun s3 H3 W3 ↦ ?_, trivial⟩
  have K3 := W3.ke (rs := [.rbx]) rfl (by simp [toHb, same])
  have F3 := K3.same sumsR
  have B3 := K3.blk he H2.run (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ _ _ _ ↦ ⟨id, fun h ↦ noHeap rfl h⟩
  have X : Same (FrB m0 sumsR) st.data.dmem s3.data.dmem := Same.trans F2 F3
  have B : BlSame ((Z, 1944) :: polyBlocks P Q e p) st.data.dmem s3.data.dmem := B12.trans B3
  have Bp : Same (BlB P.blocks) st.data.dmem s3.data.dmem := BlSame.sm fun b hb ↦ B b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))))
  have Xs : ∀ {R : List (Nat × Nat)}, subR R sumsR = true → Same (FrB m0 R) st.data.dmem s3.data.dmem := fun h ↦ X.mono fun _ hq ↦ hq.sub h
  have w3 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toHb.words → v.eval (VEnv s2.data (a.call rt S m0).dc [] [] (fun _ ↦ 0) 0) = y → WordAt s3.data.dmem (lf m0 o) 8 y.toNat := fun {o v y} h hv ↦ by
    rw [show lf m0 o = (a.call rt S m0).l + BitVec.ofNat 64 (o + 16) from lf_eq (a.call rt S m0) o]
    exact hv ▸ W3.fw h rfl
  have r14 : reg s2.data .r14 = BitVec.ofNat 64 n := (K2.regs .r14 rfl).trans (W1.reg (v := lS 168) (by simp [toHa]) (ld w152))
  have hnn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hrs, hst⟩ := at_zero V.drive
  refine .done _ (.inl ⟨H3.pc, q, σ2, ?_, hal 3 (by decide) (show 2 ^ 3 ≤ 24 * n by omega)⟩)
  exact
    { toCommon := Common.next V.toCommon H3.run H3.rbp H3.df H3.saved (Xs (by decide)) Bp V.ground V.drive
      rsp := H3.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      range := by decide
      r15 := W3.reg (v := .lit 0) (by simp [toHb]) rfl
      rdi := (W3.reg (v := .ptr 0 5328) (by simp [toHb]) rfl).trans (lf_eq (a.call rt S m0) 5312).symm
      rbx := (K3.regs .rbx (by simp)).trans ((K2.regs .rbx rfl).trans ((W1.reg (v := .reg .rbx) (by simp [toHa, same]) rfl).trans V.rbx))
      wordsR := V.wordsR.congr (Xs (by decide)) Bp
      field := V.field.congr (Xs (by decide)) B.sm (by simp [polyBlocks, fieldBlocks]) (by simp [polyBlocks, fieldBlocks])
      polysPtr := fwSame X (by decide) V.polysPtr
      polys := fun j hj ↦ skipWordsSame B.sm (V.polys j hj) fun i hi ↦ by rw [add_add_ofNat]; exact blB_of (n := 38400) (by simp [polyBlocks]) (by omega)
      nSums := w3 (o := 312) (v := .lit 81) (y := 81#64) (by simp [toHb]) rfl
      sumsAt := fun j hj ↦ by
        have hj : j < 81 := hj
        obtain ⟨y, h1, h2⟩ := V.sums j hj
        have h1 : ElemAt st.data.dmem (Z + BitVec.ofNat 64 (24 * j)) y.toE := h1
        rw [h2] at h1
        exact elemSame B.sm h1 fun t ht ↦ by rw [add_add_ofNat]; exact blB_of (n := 1944) (by simp) (by omega)
      sumsOf := by rw [hst]; exact ProverAsm.Model.KeccakGkr.Layer.skipInv_start hb.1 hb.2 a.claim hlen x.s
      pointVec := ⟨by have h := w3 (o := 1432) (v := .reg .r14) (by simp [toHb]) r14; rwa [hnn] at h, w3 (o := 1440) (v := .reg .rax) (by simp [toHb]) hg, w3 (o := 1448) (v := .lit 0) (y := 0#64) (by simp [toHb]) rfl⟩
      point := fun j hj ↦ absurd hj (Nat.not_lt_zero _) }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.sums_to_head
