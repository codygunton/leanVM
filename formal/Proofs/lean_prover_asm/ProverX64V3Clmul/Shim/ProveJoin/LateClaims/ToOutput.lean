import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.ToTable
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutAll
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.LateUse
import ProverX64V3Clmul.Shim.ProveJoin.Rows.LateKit
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Values
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Inputs
import ProverAsm.Model.KeccakGkr.Verifier.Equiv
import ProverAsm.Heavy

/-!
# From the table of the seven challenges to the output claim

- `keccak_width`: the KECCAK table of an honest run has 137 columns.
- `to_output`: 5585 to 5841. The output claim at 1712 of the frame is the specification's at the seven challenges (`outputAt`), its three arrays in held blocks.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Statement hiding WordAt
open ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Prove ProverAsm.Contract.Bus
open ProverAsm.Statement.Bus (EsAt VecEAt tableClaim TableInputData)
open ProverAsm.Contract.Bus.TableInputs (bufBlock)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home OwnSame own_nodup own_live inRange_lt' clear)
open ProverAsm.Bus.X64.ProductsInto (limbW)
open ProverAsm.Model.Bus.Stages (busInputs)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.End (HeapBlock)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier

set_option maxRecDepth 2000

/-- **The KECCAK table of an honest run has 137 columns.** -/
theorem keccak_width {x : ProverAsm.Statement.Input} {v : LateVals} {sp : Sponge} {bytes : List UInt8} (h : TablesRun x v sp bytes) (chi : List E) : (tableClaim chi (v.ts.getD 5 default)).2.length = 137 := by
  obtain ⟨⟨⟨t, -, hW⟩, -⟩, -, ⟨-, hc⟩, ht, -⟩ := h
  have hcol := (honest_cols hW 5 (by decide)).1
  have hlen : v.ts.length = 6 := by
    have := congrArg List.length ht
    rw [List.length_map] at this
    rw [this]
    simp [busInputs, ProverAsm.Model.Table.tableInputs]
  have e : (ProverAsm.Contract.Bus.toInput (v.ts.getD 5 default)).cols = (v.a.colsA.toList.drop (globalColumnBases.getD 5 0)).take (tables.getD 5 default).width := by
    have h5 := congrArg (fun l ↦ l[5]?) ht
    simp only [List.getElem?_map] at h5
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 5 < v.ts.length)] at *
    simp only [Option.map_some, Option.getD_some] at h5 ⊢
    have h6 : (busInputs v.a v.s v.xi)[5]?.map (·.cols) = some ((v.a.colsA.toList.drop (globalColumnBases.getD 5 0)).take (tables.getD 5 default).width) := rfl
    rw [← h5] at h6
    exact Option.some.inj h6
  have e2 := congrArg List.length e
  have w : (tables.getD 5 default).width = 137 := by decide +kernel
  rw [← hc, w] at hcol
  have e3 : (ProverAsm.Contract.Bus.toInput (v.ts.getD 5 default)).cols.length = (v.ts.getD 5 default).cols.length := List.length_map _
  rw [e3, w, List.length_take, List.length_drop, Array.length_toList] at e2
  show (List.map _ _).length = 137
  rw [List.length_map]
  omega

/-- The output claim's words are an `OutputClaim` of the specification. -/
theorem output_held [Kraken.Labels] {own : List (BitVec 64 × Nat)} {d : DataMem} {m0 : MachineData} {q w v : BitVec 64} {zs : List E} {evals : List (List E × List E)} {c : List E × List E} (hc : evals.getD opKeccak default = c)
    (hw : NoWrap (fr m0 1712) 96) (F : FrWords m0 d 1712 (claimWords c.1.length q w v (outSum (eqTable zs).toList c.2 36))) (h1 : EsAt d q c.1)
    (h2 : EsAt d w (ProverAsm.Model.KeccakGkr.Stage.weightsOf outputWordWindows ((eqTable zs).toList.take 36) 1600).toList)
    (h3 : EsAt d v (ProverAsm.Model.KeccakGkr.Stage.weightsOf inputWordWindows (((eqTable zs).toList.drop 48).take 27) 4096).toList) (hg : (q ≠ 0 ∧ q.toNat % 8 = 0) ∧ (w ≠ 0 ∧ w.toNat % 8 = 0) ∧ (v ≠ 0 ∧ v.toNat % 8 = 0))
    (b1 : ∀ b ∈ bufBlock q (24 * c.1.length), b ∈ own) (b2 : (w, 38400) ∈ own) (b3 : (v, 98304) ∈ own) (hn : c.1.length < 2 ^ 63) : OutputHeld own d (fr m0 1712) (outputAt zs evals) := by
  have us : ∀ {o n : Nat}, n < 2 ^ 64 → ProverAsm.Runtime.WordAt d (fr m0 (1712 + o)) 8 (BitVec.ofNat 64 n).toNat → UsizeAt d (off (fr m0 1712) o) n := fun {o n} hn h ↦ by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, fr_add] at h
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt h
  have up : ∀ {o : Nat} {p : BitVec 64}, ProverAsm.Runtime.WordAt d (fr m0 (1712 + o)) 8 p.toNat → UsizeAt d (off (fr m0 1712) o) p.toNat := fun {o p} h ↦ by
    rw [fr_add] at h
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt h
  have f : ∀ i < 12, ProverAsm.Runtime.WordAt d (fr m0 (1712 + 8 * i)) 8 ((claimWords c.1.length q w v (outSum (eqTable zs).toList c.2 36)).getD i 0).toNat := F
  have e0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero a
  have oo : ∀ i j, off (off (fr m0 1712) i) j = off (fr m0 1712) (i + j) := fun i j ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have l2 : (ProverAsm.Model.KeccakGkr.Stage.weightsOf outputWordWindows ((eqTable zs).toList.take 36) 1600).toList.length = 1600 := by rw [Array.length_toList]; exact ProverAsm.Verifier.X64.accW_size
  have l3 : (ProverAsm.Model.KeccakGkr.Stage.weightsOf inputWordWindows (((eqTable zs).toList.drop 48).take 27) 4096).toList.length = 4096 := by rw [Array.length_toList]; exact ProverAsm.Verifier.X64.accW_size
  have hb1 : Held own q (24 * c.1.length) := by
    by_cases h0 : c.1.length = 0
    · exact .inl (by omega)
    · exact .inr ⟨(q, 24 * c.1.length), b1 _ (by unfold bufBlock; rw [ite_eq_right (by omega)]; exact List.mem_singleton.mpr rfl), rfl, le_rfl⟩
  have w1 : (ProverAsm.Model.KeccakGkr.Stage.weightsOf outputWordWindows ((eqTable zs).toList.take 36) 1600).toList = keccakOutputWeights ((eqTable zs).toList.take keccakOutputWords) := by
    rw [← ProverAsm.Model.KeccakGkr.Verifier.outputWeights_eq]
    unfold ProverAsm.Model.KeccakGkr.Verifier.outputWeights
    rw [List.take_take]
    rfl
  have w2 : ProverAsm.Model.KeccakGkr.Stage.weightsOf inputWordWindows (((eqTable zs).toList.drop 48).take 27) 4096 = ProverAsm.Model.KeccakGkr.Stage.inputWeights (((eqTable zs).toList.drop keccakInputBase).take keccakInputWords) := by
    unfold ProverAsm.Model.KeccakGkr.Stage.inputWeights
    rw [List.take_take]
    rfl
  unfold outputAt OutputHeld
  simp only [hc]
  refine ⟨⟨q, ⟨⟨c.1.length, e0 _ ▸ us (by omega) (f 0 (by decide)), up (f 1 (by decide)), us (by omega) (f 2 (by decide)), le_rfl, hn, hg.1⟩, h1⟩, hb1⟩,
    ⟨w, ⟨⟨1600, us (by decide) (f 3 (by decide)), ?_, ?_, ?_, by decide, hg.2.1⟩, w1 ▸ h2⟩, ?_⟩, ⟨v, ⟨⟨4096, us (by decide) (f 6 (by decide)), ?_, ?_, ?_, by decide, hg.2.2⟩, w2 ▸ h3⟩, ?_⟩, ?_⟩
  · rw [oo]; exact up (f 4 (by decide))
  · rw [oo, ← w1, l2]; exact us (by decide) (f 5 (by decide))
  · rw [← w1, l2]
  · rw [← w1, l2]; exact .inr ⟨_, b2, rfl, le_rfl⟩
  · rw [oo]; exact up (f 7 (by decide))
  · rw [oo, ← w2, l3]; exact us (by decide) (f 8 (by decide))
  · rw [← w2, l3]
  · rw [← w2, l3]; exact .inr ⟨_, b3, rfl, le_rfl⟩
  · show BytesAt d (off (fr m0 1712) 72) (List.foldl _ _ _).toBytes
    rw [show List.foldl (· + ·) 0 (List.zipWith (· * ·) ((eqTable zs).toList.take keccakOutputWords) ((c.2.drop keccakOut).take keccakOutputWords)) = outSum (eqTable zs).toList c.2 36 from outSum_all.symm]
    intro i hi
    have h24 : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
    have hj : i / 8 < 3 := by omega
    have g : ProverAsm.Runtime.WordAt d (fr m0 (1712 + 8 * (9 + i / 8))) 8 (limbW (outSum (eqTable zs).toList c.2 36) ⟨i / 8, hj⟩).toNat := by
      have := f (9 + i / 8) (by omega)
      obtain h | h | h : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 := by omega
      all_goals
        simp only [h] at this ⊢
        exact this
    have g2 := g.byte (i := i % 8) (by omega)
    have g3 := ProverAsm.Bus.X64.ProductsInto.E.toBytes_getElem? (outSum (eqTable zs).toList c.2 36) hj (Nat.mod_lt i (by decide))
    obtain ⟨hl, g4⟩ := List.getElem?_eq_some_iff.mp g3
    rw [← fr_add, show 1712 + 8 * (9 + i / 8) + i % 8 = 1712 + 72 + i by omega, fr_add, fr_add] at g2
    refine g2.trans ?_
    rw [← show (outSum (eqTable zs).toList c.2 36).toBytes[8 * (i / 8) + i % 8] = _ from g4, Sym.byteOf, Nat.pow_mul] <;> first | rfl | (congr 1; omega)

#guard_axioms keccak_width
#guard_axioms output_held

section
variable [Host] {rt : Runtime} {S Sw : Nat} {σ σ' σ1 : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own1 o1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {cd : Nat} {st st1 : MachineState} {R : MachineState → Prop} {x : ProverAsm.Statement.Input} {v : LateVals} {sp : Sponge} {bytes : List UInt8}
  {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb cb t0 buf : BitVec 64} {cap : Nat} {b : LiveBlocks}

/-- **The code is at 5841**, in the state `st'`, `d1` the memory at the table sumcheck's return: the output claim is at 1712, the challenge `r_pi` at 928, the sponge at 960, the bus's result at 320 and the tables' claims at 816. -/
structure AtOutput (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (own1 o1 : List (BitVec 64 × Nat)) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (k : Nat) (s0 : MachineState)
    (d1 : DataMem) (sp : Sponge) (evals : List (List E × List E)) (cb : BitVec 64) (cap : Nat) (t0 : BitVec 64) (ob : List (BitVec 64 × Nat)) (σ' : RtState) (st' : MachineState) : Prop where
  here : Here rt S σ T pool wp tb cell sc own1 own1 m0 lines k s0 (tableL ++ claimL) d1 5841 (ob ++ (cb, 56 * cap) :: o1) ((cb, 56 * cap) :: o1) σ' st'
  output : OutputHeld (ob ++ (cb, 56 * cap) :: o1) st'.data.dmem (fr m0 1712) (outputAt (sevenAt sp) evals)
  array : ProverAsm.Runtime.WordAt d1 (fr m0 1720) 8 t0.toNat
  first : BytesAt st'.data.dmem (fr m0 928) (drawAt sp 0).toBytes
  sponge : ProverAsm.Statement.TranscriptTier.FsAt st'.data.dmem (fr m0 960) (drawn sp 8)
  bus : ∀ i < 120, st'.data.dmem.get? (fr m0 (320 + i)) = d1.get? (fr m0 (480 + i))
  tables : ∀ i < 24, st'.data.dmem.get? (fr m0 (816 + i)) = d1.get? (fr m0 (1712 + i))
  emptyA : EmptyAt st'.data.dmem m0 1848
  emptyB : EmptyAt st'.data.dmem m0 1872

/-- **The output claim is made**, or an allocation was refused. -/
theorem to_output (C : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own1 0 st.data) (hpl : Placed peCode cd) (B : BusCalls rt rt.budget Sw tb cell offS) (hS : rt.budget + 127424 ≤ S)
    (H1 : Held1 x T' mx v sp bytes σ' own1 o1 q stack bufs zb cb cap b st.data) (A : AtTable rt S σ' T' pool' wp' tb cell sc' own1 o1 (atEntry mx st.data) lines cd st st.data.dmem sp cb cap t0 buf σ1 st1) (stop : ∀ st', Refused cd st st' → R st')
    (cont : ∀ st' σ'' ob, AtOutput rt S σ' T' pool' wp' tb cell sc' own1 o1 (atEntry mx st.data) lines cd st st.data.dmem sp v.evals cb cap t0 ob σ'' st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st1 := by
  obtain ⟨U, V, N⟩ := out_use C B hS
  have H := C.home
  set m0 := atEntry mx st.data with hm0
  let own := (cb, 56 * cap) :: o1
  obtain ⟨t, hv, hb, hi⟩ := H1.tables
  obtain rfl : t = t0 := by
    obtain ⟨_, -, h, -⟩ := hv
    have h := (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2
    rw [show off (xf mx 1712) 8 = fr m0 1720 from (xf_add mx 1712 8).symm, A.array.2] at h
    exact (BitVec.eq_of_toNat_eq h).symm
  have c6 : ProverAsm.Statement.Bus.claimsBytes * 6 = 288 := rfl
  obtain ⟨⟨t', zt⟩, hzm, ht', hzt⟩ := hb.resolve_left (by rw [c6]; decide)
  obtain rfl : t' = t := ht'
  rw [c6] at hzt
  have up : ∀ {c}, c ∈ o1 → c ∈ own := fun h ↦ List.mem_cons_of_mem _ h
  obtain ⟨⟨pp, ⟨⟨c1, -, u2, u3, -, hc63, -⟩, e1⟩, hh1⟩, ⟨vp, ⟨⟨c2, -, u5, u6, -⟩, e2⟩, hh2⟩⟩ := hi 5 (by decide)
  set cl := tableClaim v.chi (v.ts.getD 5 default) with hcl
  have hw137 : cl.2.length = 137 := keccak_width H1.run v.chi
  have wd : ∀ {o n : Nat} {a : BitVec 64}, a = t' + BitVec.ofNat 64 o → o + 8 ≤ 288 → UsizeAt st.data.dmem a n → ProverAsm.Runtime.WordAt st1.data.dmem (t' + BitVec.ofNat 64 o) 8 n := fun {o n a} ha ho h ↦ by
    have h := ProverAsm.Bus.X64.wordAt_of_usizeAt h
    rw [ha] at h
    refine h.of_agree fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact A.here.same _ (up hzm) _ (inRange_lt' (by simp only; omega))
  have ofo : ∀ i j, off (off t' i) j = t' + BitVec.ofNat 64 (i + j) := fun i j ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨⟨vp', zv⟩, hvm, hv', hzv⟩ := hh2.resolve_left (by rw [hw137]; decide)
  obtain rfl : vp' = vp := hv'
  rw [hw137] at hzv
  have es : ∀ {p : BitVec 64} {xs : List E}, EsAt st.data.dmem p xs → Held o1 p (24 * xs.length) → EsAt st1.data.dmem p xs := fun {p xs} he hh ↦ by
    by_cases h0 : xs.length = 0
    · rw [List.length_eq_zero_iff.mp h0] at he ⊢
      exact ⟨he.1, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · obtain ⟨c, hc, rfl, hle⟩ := hh.resolve_left (by omega)
      exact esAt_same A.here.same (up hc) hle he
  have hev : v.evals.getD opKeccak default = cl := by
    unfold LateVals.evals
    have hl : v.ts.length = 6 := by
      have := congrArg List.length H1.run.tables
      rw [List.length_map] at this
      rw [this]
      simp [busInputs, ProverAsm.Model.Table.tableInputs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, show opKeccak = 5 from rfl, List.getElem?_eq_getElem (by omega : 5 < v.ts.length), hcl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 5 < v.ts.length)]
    rfl
  have hx7 : (eqTable (sevenAt sp)).toList.length = 128 := by rw [ProverAsm.Mle.eqTable_eq, Array.length_toList, Array.size_ofFn, show (sevenAt sp).length = 7 by simp [sevenAt]]; rfl
  refine out_all hzt H hpl U V N A.here.pc A.here.kept A.here.reach A.rbx (up hzm) A.ptr A.len A.tag (wd (o := 248) (ofo _ _) (by decide) u2) (wd (o := 256) (ofo _ _) (by decide) u3) (wd (o := 272) (ofo _ _) (by decide) u5)
    (wd (o := 280) (ofo _ _) (by decide) (hw137 ▸ u6)) (es e1 hh1) (hh1.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, up hc, h⟩) A.table hx7 (up hvm) (by omega) (es e2 hh2) hw137 stop fun st' σ2 qq w vv h2 F g1 g2 g3 g4 ↦ ?_
  let ob := (vv, 98304) :: (w, 38400) :: bufBlock qq (24 * cl.1.length)
  have hob : (vv, 98304) :: (w, 38400) :: (bufBlock qq (24 * cl.1.length) ++ own) = ob ++ own := rfl
  have fr2 : ∀ {o v : Nat}, clear claimL o 8 = true → o + 8 ≤ 2888 → ProverAsm.Runtime.WordAt st1.data.dmem (fr m0 o) 8 v → ProverAsm.Runtime.WordAt st'.data.dmem (fr m0 o) 8 v := fun hc ho hw ↦ h2.frame.word hc ho hw
  have by2 : ∀ {o n i : Nat}, clear claimL o n = true → o + n ≤ 2888 → i < n → st'.data.dmem.get? (fr m0 o + BitVec.ofNat 64 i) = st1.data.dmem.get? (fr m0 o + BitVec.ofNat 64 i) := fun hc ho hi ↦ h2.frame.byte hc ho hi
  refine cont st' σ2 ob ⟨⟨h2.pc, h2.kept, frSame_add (A.here.frame.mono rfl) h2.frame rfl, A.here.same.trans h2.same, h2.reach⟩, ?_, A.array, scalar_keep A.first h2.frame rfl (by omega), fs_same A.sponge h2.frame rfl, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
  · refine output_held hev (ProverX64V3Clmul.Shim.ProveJoin.LateClaims.fr_wrap H (by decide)) F g1 g2 g3 g4 (fun c hc ↦ List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self ?_
    have := e1.1
    unfold NoWrap at this
    omega
  · have := by2 (o := 320) (n := 120) rfl (by decide) hi
    rw [← fr_add] at this
    exact this.trans (A.bus i hi)
  · have := by2 (o := 816) (n := 24) rfl (by decide) hi
    rw [← fr_add] at this
    exact this.trans (A.tables i hi)
  · exact ⟨fr2 rfl (by omega) A.emptyA.1, fr2 rfl (by omega) A.emptyA.2.1, fr2 rfl (by omega) A.emptyA.2.2⟩
  · exact ⟨fr2 rfl (by omega) A.emptyB.1, fr2 rfl (by omega) A.emptyB.2.1, fr2 rfl (by omega) A.emptyB.2.2⟩

end

#guard_axioms to_output

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
