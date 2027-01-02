module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndCopy
import ProverAsm.Runtime.X64.PoolInit.Kit
import ProverAsm.Heavy

/-!
# The return of `prove_layer` (x86-64)

From 9927 to the return: the registers come back (`leave`), and the state is the contract's (`post`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt drive ProveLayerPost claimBlocks scratchBlocks ClaimAt natAt_of_wordAt)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round hiding toF_add toF_toE
open ToRound ToSkip
open ProverAsm.Contract.Bus.Rows (rbpSlots)

set_option Elab.async false

@[expose] public section

/-- At the `retq`: nothing is written, and each register is the word that its `popq` read. -/
def leaveOk (lf : Leaf) : Bool :=
  decide (lf.stop = .ret (.load 1 48 8)) && writesWithin lf.S [] && decide (lf.S.reg .rsp = some (.ptr 1 56)) && decide (lf.S.reg .rbx = some (.load 1 0 8)) && decide (lf.S.reg .r12 = some (.load 1 8 8)) &&
    decide (lf.S.reg .r13 = some (.load 1 16 8)) && decide (lf.S.reg .r14 = some (.load 1 24 8)) && decide (lf.S.reg .r15 = some (.load 1 32 8)) && decide (lf.S.reg .rbp = some (.load 1 40 8))

end

public section

theorem leaveRun : ∃ lv, run code jumpTargets [] 9927 (sS [] [] [56] [(.rbp, .ptr 1 40)] [] [] [] [] []) = some lv ∧ lv.all leaveOk = true := ranOk_get (by heavy_decide)

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {pv : VecHdr} {σ : RtState} {sp : Sponge} {pf : List UInt8} {st s0 : MachineState} {M : MachineState → Prop}

/-- **The registers come back and the function returns** (9927). -/
theorem leave (hp : Placed code k) (he : LEntry c) (h : AtL k c lines bl sp pf pv σ 9927 st)
    (cont : ∀ st', st'.pc = retOf c.m0 → rspOf st'.data = rspOf c.m0 + 8#64 → (∀ r, calleeSaved r = true → reg st'.data r = reg c.m0 r) → st'.data.df = false → LRun c lines bl sp pf pv σ st'.data → (∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) → Goes k s0 M st') :
    Goes k s0 M st := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := he.rsp_toNat
  obtain ⟨-, -, l3, l4⟩ := he.l_ok
  have hnw : NoWrap c.base 56 := by unfold NoWrap; omega
  have hin : ∀ {q}, InRange c.base 56 q → scratchRet c.m0 c.N q := fun hq ↦ by
    have := (ProverX64V3Clmul.Runtime.inRange_iff hnw).mp hq
    exact he.stack_iff.mpr (by omega)
  have hmap : ∀ {q}, InRange c.base 56 q → (st.data.dmem.get? q).isSome := fun hq ↦ h.run.stackMapped he (hin hq)
  have hB : ∀ b ∈ [(c.base, 56)], Reg1 c.dc st.data b := fun b hb ↦ by
    obtain rfl := List.mem_singleton.mp hb
    refine ⟨show 0 < 56 by decide, fun i hi ↦ hmap (inRange_of_lt _ hi), hnw, fun q hq hq' ↦ ?_⟩
    have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hnw).mp hq
    have h2 := (ProverX64V3Clmul.Runtime.inRange_iff (show c.l.toNat + 74480 ≤ 2 ^ 64 by omega)).mp hq'
    omega
  obtain ⟨lv, hw, hok⟩ := leaveRun
  have hbs : ∀ i j : Nat, i + j = 48 → c.base + BitVec.ofNat 64 i = rspOf c.m0 - BitVec.ofNat 64 j := fun i j hij ↦ by
    apply BitVec.eq_of_toNat_eq
    have a1 : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
    have a2 : (rspOf c.m0 - BitVec.ofNat 64 j).toNat = (rspOf c.m0).toNat - j := by rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [a1, a2]
    omega
  have hm := sE_match (ret := 0) (w := []) (r := [(c.base, 56)]) he h.toBase (fx := []) rfl (sw := []) (sr := [56]) ⟨rfl, trivial⟩ ⟨rfl, rfl⟩ (kn := [(.rbp, .ptr 1 40)]) ⟨h.rbp.trans (hbs 40 8 rfl).symm, trivial⟩ (al := []) trivial [] (vs := []) trivial (wds := []) trivial
    (bd := []) trivial
  have hwf := sE_wf (ret := 0) he h.toBase (fx := []) rfl (w := []) (r := [(c.base, 56)]) (fun _ h ↦ absurd h List.not_mem_nil) hB .nil fun _ h ↦ absurd h List.not_mem_nil
  have hL := List.all_eq_true.mp hok
  refine Goes.bind (Goes.of (N := fun st' ↦ ∃ lf ∈ lv, lf.Holds (sE st.data c [] [] [(c.base, 56)] 0) k st') (walk_cases hp hw hwf (fun lf hlf ↦ ?_) h.pc hm fun lf hlf st' hl ↦ .done _ ⟨lf, hlf, hl⟩)) fun st' ⟨lf, hlf, hl⟩ ↦ ?_
  · have := hL lf hlf
    simp only [leaveOk, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1.1]; trivial
  have := hL lf hlf
  simp only [leaveOk, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := this
  have same : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hl.1.sameOutside_within hwf h2 q fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
  have rg := fun {r v} (hx : lf.S.reg r = some v) ↦ hl.1.regs r v hx
  have sv : ∀ {r : Reg64} {o j : Nat}, lf.S.reg r = some (.load 1 o 8) → o + j = 48 → (r, rspOf c.m0 - BitVec.ofNat 64 j) ∈ rbpSlots c.m0 → reg st'.data r = reg c.m0 r := fun {r o j} h1 h2 h3 ↦ by
    have hv := h.saved _ h3
    dsimp only at hv
    rw [← hbs o j h2] at hv
    refine (rg h1).trans ((ev_load (r := 0) (rs := [(c.base, 56)]) (c := c) rfl hv).trans ?_)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine cont st' ?_ ?_ (fun r hr ↦ ?_) (hl.1.df.trans h.df) ?_ same
  · have hpc := hl.2.2
    rw [h1] at hpc
    refine hpc.trans ((ProverAsm.Runtime.X64.PoolInit.retOf_load (m := {st.data with regs := c.m0.regs}) (fun i hi ↦ ?_) fun i hi ↦ ?_).trans h.run.ret)
    · show (st.data.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i)).isSome
      have := hmap (inRange_of_lt c.base (show 48 + i < 56 by omega))
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hbs 48 0 rfl, show rspOf c.m0 - BitVec.ofNat 64 0 = rspOf c.m0 from BitVec.sub_zero _] at this
    · show st.data.dmem.get? (c.base + BitVec.ofNat 64 (48 + i)) = st.data.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hbs 48 0 rfl, show rspOf c.m0 - BitVec.ofNat 64 0 = rspOf c.m0 from BitVec.sub_zero _]
  · refine (rg h3).trans ?_
    show c.base + BitVec.ofNat 64 56 = _
    rw [show BitVec.ofNat 64 56 = BitVec.ofNat 64 48 + 8#64 from rfl, ← BitVec.add_assoc, hbs 48 0 rfl, show rspOf c.m0 - BitVec.ofNat 64 0 = rspOf c.m0 from BitVec.sub_zero _]
  · have := NativeRustcX64.calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [sv (j := 48) h4 rfl (by simp [rbpSlots]), sv (j := 8) h9 rfl (by simp [rbpSlots]), sv (j := 40) h5 rfl (by simp [rbpSlots]), sv (j := 32) h6 rfl (by simp [rbpSlots]), sv (j := 24) h7 rfl (by simp [rbpSlots]), sv (j := 16) h8 rfl (by simp [rbpSlots])]
  · exact h.run.write he (Wk := fun _ ↦ False) (fun q hq ↦ by rw [same q]; exact hq) (fun q _ ↦ same q) fun _ h ↦ h.elim

end

/-! ## The layouts of the result -/

section
variable {R : BitVec 64 → Prop} {d : DataMem}

theorem natR {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hR : ∀ i < 8, R (a + BitVec.ofNat 64 i)) : ProverAsm.Statement.NatAt R d a 8 v := by
  have := natAt_of_wordAt h (h.2 ▸ Skip.wordOf_lt8 _ _)
  exact ⟨this.1, this.2.1, fun i hi ↦ hR i (by simpa [ProverAsm.Statement.leBytes] using hi)⟩

theorem f192R {a : BitVec 64} {x : E} (h : ElemAt d a x) (hR : ∀ i < 24, R (a + BitVec.ofNat 64 i)) : ProverAsm.Statement.F192At R d a x := by
  obtain ⟨h0, h1, h2⟩ := elem_words.mp h
  refine ⟨natR h0 fun i hi ↦ hR i (by omega), natR h1 fun i hi ↦ ?_, natR h2 fun i hi ↦ ?_⟩
  · have := hR (8 + i) (by omega); rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have := hR (16 + i) (by omega); rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- A slice of elements. -/
theorem sliceR {p : BitVec 64} {n : Nat} {f : Nat → E} {xs : List E} (h : ElemsAt d p n f) (hl : xs.length = n) (hx : ∀ i (hi : i < xs.length), xs[i] = f i) (h0 : p.toNat ≠ 0) (h8 : p.toNat % 8 = 0) (hN : p.toNat + 24 * n ≤ 2 ^ 64)
    (hR : ∀ j < 24 * n, R (p + BitVec.ofNat 64 j)) : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At R) d p.toNat xs := by
  refine ⟨h0, h8, by rw [hl]; exact hN, fun i hi ↦ ?_⟩
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, hx i hi]
  refine f192R (h i (hl ▸ hi)) fun t ht ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hR _ (by omega)

end

section
variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {pv : VecHdr} {σ : RtState} {sp : Sponge} {pf : List UInt8} {P : Ptrs3} {w1 : BitVec 64} {s y : E} {rs : List E} {f : Nat → E} {m : MachineData}

/-- **The next claim at the result's address.** -/
theorem claim_at (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) (h1 : (w1, 38400) ∈ bl) (h2 : (P.point, 24 * rs.length) ∈ bl) (hr : 0 < rs.length) (ho8 : c.out.toNat % 8 = 0) (hw8 : w1.toNat % 8 = 0) (hp8 : P.point.toNat % 8 = 0)
    (H : Res c P w1 s y rs.length rs.length m.dmem) (out : ElemsAt m.dmem w1 1600 f) (pt : ElemsAt m.dmem P.point rs.length fun i ↦ rs.getD i 0) :
    ClaimAt (fun p ↦ InRange c.out 456 p ∨ InRegions (claimBlocks (P.point, rs.length) (w1, 1600)) p) m.dmem c.out (P.point, rs.length) (w1, 1600) ⟨y, keccakInstanceWeights s, rs, (List.range 1600).map f⟩ := by
  have hcb : claimBlocks (P.point, rs.length) (w1, 1600) = [(P.point, 24 * rs.length), (w1, 38400)] := by
    unfold claimBlocks
    rw [ite_eq_right (show ¬(P.point, rs.length).2 = 0 from Nat.ne_of_gt hr), ite_eq_right (show ¬(w1, 1600).2 = 0 by simp)]
    rfl
  rw [hcb]
  have hoN : c.out.toNat + 456 ≤ 2 ^ 64 := (he.rsOk (c.out, 456) (List.mem_cons_self ..)).1
  have L := R.frame.2.2.1.2.2
  obtain ⟨-, n1, z1, -⟩ := L _ (R.blocks _ h1).1
  obtain ⟨-, n2, z2, -⟩ := L _ (R.blocks _ h2).1
  have nz : ∀ {a : BitVec 64}, a ≠ 0 → a.toNat ≠ 0 := fun h e ↦ h (BitVec.eq_of_toNat_eq e)
  have n1 : w1.toNat + 38400 ≤ 2 ^ 64 := n1
  have n2 : P.point.toNat + 24 * rs.length ≤ 2 ^ 64 := n2
  have rO : ∀ {j}, j < 456 → InRange c.out 456 (c.out + BitVec.ofNat 64 j) := fun h ↦ inRange_of_lt _ h
  have hd : ∀ {o v : Nat}, WordAt m.dmem (c.out + BitVec.ofNat 64 o) 8 v → o + 8 ≤ 456 → ProverAsm.Statement.NatAt (fun p ↦ InRange c.out 456 p ∨ InRegions [(P.point, 24 * rs.length), (w1, 38400)] p) m.dmem (c.out + BitVec.ofNat 64 o) 8 v := fun h h' ↦
    natR h fun i hi ↦ .inl (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact rO (by omega))
  have w0 := H.words (0, rs.length) (by simp)
  have w8 := H.words (8, P.point.toNat) (by simp)
  have w16 := H.words (16, rs.length) (by simp)
  have w24 := H.words (24, 1600) (by simp)
  have w32 := H.words (32, w1.toNat) (by simp)
  have w40 := H.words (40, 1600) (by simp)
  have e0 : c.out + BitVec.ofNat 64 0 = c.out := BitVec.add_zero _
  have e2 : ∀ a b : Nat, c.out + BitVec.ofNat 64 a + BitVec.ofNat 64 b = c.out + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmu := length_mu s
  have h72 : (c.out + BitVec.ofNat 64 72).toNat = c.out.toNat + 72 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨rs.length, P.point.toNat, ?_, hd w8 (by decide), hd w16 (by decide), Nat.le_refl _, by omega, sliceR pt rfl (fun i hi ↦ (List.getD_eq_getElem _ _ hi).symm) (nz z2) hp8 n2 fun j hj ↦ .inr ⟨(P.point, 24 * rs.length), by simp, inRange_of_lt _ hj⟩⟩, ?_, w8,
    ⟨1600, w1.toNat, hd w24 (by decide), ?_, ?_, ?_, by decide, sliceR out (by simp) (fun i hi ↦ by simp) (nz z1) hw8 n1 fun j hj ↦ .inr ⟨(w1, 38400), by simp, inRange_of_lt _ hj⟩⟩, w24, w32, f192R H.val fun i hi ↦ .inl (by rw [e2]; exact rO (by omega)), hmu,
    sliceR H.mu hmu (fun i hi ↦ (List.getD_eq_getElem _ _ hi).symm) (show (c.out + BitVec.ofNat 64 72).toNat ≠ 0 by omega) (show (c.out + BitVec.ofNat 64 72).toNat % 8 = 0 by omega) (show (c.out + BitVec.ofNat 64 72).toNat + 24 * 16 ≤ 2 ^ 64 by omega) fun j hj ↦ .inl (by rw [e2]; exact rO (by omega))⟩
  · have := hd w0 (show 0 + 8 ≤ 456 by decide); rwa [e0] at this
  · rwa [e0] at w0
  · have := hd w32 (show 32 + 8 ≤ 456 by decide); rwa [show 32 = 24 + 8 from rfl, ← e2] at this
  · have := hd w40 (show 40 + 8 ≤ 456 by decide); rw [show 40 = 24 + 16 from rfl, ← e2] at this; simpa using this
  · simp

/-- **The contract's postcondition at the return.** -/
theorem post (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) (saved : ∀ r, calleeSaved r = true → reg m r = reg c.m0 r) (df : m.df = false) (h1 : (w1, 38400) ∈ bl) (h2 : (P.point, 24 * rs.length) ∈ bl) (hr : 0 < rs.length)
    (hne : (P.point, 24 * rs.length) ≠ (w1, 38400)) (ho8 : c.out.toNat % 8 = 0) (hw8 : w1.toNat % 8 = 0) (hp8 : P.point.toNat % 8 = 0) (H : Res c P w1 s y rs.length rs.length m.dmem) (out : ElemsAt m.dmem w1 1600 f)
    (pt : ElemsAt m.dmem P.point rs.length fun i ↦ rs.getD i 0) {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim}
    (hdr : drive (pl c.w (reg c.m0 .r8).toNat c.cl) c.sp c.pf = some (⟨y, keccakInstanceWeights s, rs, (List.range 1600).map f⟩, sp, pf)) :
    ProveLayerPost c.rt c.N c.σ c.X c.lines pl c.w c.cl c.tb c.pdb c.sp c.pf c.os c.h c.m0 m := by
  have hcb : claimBlocks (P.point, rs.length) (w1, 1600) = [(P.point, 24 * rs.length), (w1, 38400)] := by
    unfold claimBlocks
    rw [ite_eq_right (show ¬(P.point, rs.length).2 = 0 from Nat.ne_of_gt hr), ite_eq_right (show ¬(w1, 1600).2 = 0 by simp)]
    rfl
  have gv : ∀ {p}, Prov c p → ProverX64V3Clmul.KeccakGkr.Prove.Gv c.σ c.X c.lines c.h [] c.m0 p := fun h ↦ h.imp id fun h ↦ h.imp id fun h ↦ h.elim (fun h ↦ .inr (.inl h)) .inl
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := R.frame
  have hsym : Std.Symm fun a b : Region ↦ Apart a.1 a.2 b.1 b.2 := ⟨fun _ _ h ↦ h.symm⟩
  let G' : BitVec 64 → Prop := fun p ↦ (InRange c.out 456 p ∨ InRegions (scratchBlocks c.tb c.pdb) p) ∨ InRange c.ps psSize p ∨ InRegions (c.h.proof.block 1) p ∨ c.X.W c.lines c.m0.dmem p ∨ InRegions ([] : List Region) p
  have gG : ∀ {p}, oldLine c p ∨ ProofB c p → G' p := fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr (.inl (.inr (.inr h)))))) fun h ↦ .inr (.inr (.inl h))
  have f4 : ∀ {p}, (c.σ.own p ∨ Wr c p ∨ (oldLine c p ∨ ProofB c p) ∨ (c.m0.dmem.get? p).isNone) → c.σ.own p ∨ scratch c.m0 c.N p ∨ G' p ∨ (c.m0.dmem.get? p).isNone := fun h ↦ by
    rcases h with h | (h | h | h | h | h) | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl (.inl h))))
    · exact .inr (.inr (.inl (.inl (.inr h))))
    · exact .inr (.inr (.inl (.inr (.inl h))))
    · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl h))))))
    · exact .inr (.inr (.inl (gG h)))
    · exact .inr (.inr (.inr h))
  have go : ∀ {p}, σ.own p → ProverX64V3Clmul.KeccakGkr.Prove.Gv c.σ c.X c.lines c.h [] c.m0 p := fun {p} hp ↦ (F5 p hp).imp id fun h ↦ h.imp id fun h ↦ h.elim (fun h ↦ .inr (.inl h)) .inl
  refine ⟨_, sp, pf, σ, (P.point, rs.length), (w1, 1600), hdr, claim_at he R h1 h2 hr ho8 hw8 hp8 H out pt, ?_, ⟨⟨saved, fun p hp hm ↦ F1 p (fun h ↦ hp (h.imp_right fun h ↦ h.elim (fun h ↦ .inr (.inl h)) .inl)) hm⟩, F2, F3, fun p hp ↦ F4 p fun h ↦ hp (f4 h),
      fun p hp ↦ (F5 p hp).imp id fun h ↦ h.imp id gG, F6, F7⟩,
    df, fun p hp ↦ go hp, fun b hb h0 h3 h4 _ ↦ R.keep b hb h0 h3 h4, fun b hb hn p hp ↦ gv (R.newLive b hb hn p hp), R.hole, pv, R.ps, fun p hp ↦ gv (R.pvFrom p hp), lines, R.disp, fun hT ↦ by rw [List.append_nil]; exact R.since hT, fun i hi p hp ↦ gv (R.linesFrom i hi p hp),
    fun q hq ↦ R.stackX q (hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))), fun b hb ↦ ?_⟩
  · rw [hcb]
    exact List.pairwise_pair.mpr (R.blApart.forall h2 h1 hne)
  · have hb : b ∈ bl := by
      rw [hcb] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      exacts [h2, h1]
    obtain ⟨b1, b2, b3⟩ := R.blocks b hb
    refine ⟨b1, b2, fun p hp ↦ ?_⟩
    have K := R.blk_keep he hb hp
    obtain ⟨x1, x2, x3⟩ := R.blOff b hb p hp
    exact ⟨gv (b3 p hp), K.2.1, K.1, x1, x2, x3⟩

end

section
variable [Host] {k : Nat} {c : LCall} {P : Ptrs3} {rw' T Q Eb w1 : BitVec 64} {s y : E} {rs : List E} {d0 : DataMem} {sp : Sponge} {pf : List UInt8} {f : Nat → E} {st s0 : MachineState}

/-- **From the last release to the contract** (9927 to the return). -/
theorem finish (hp : Placed code k) (he : LEntry c) (hr : 0 < rs.length) (ho8 : c.out.toNat % 8 = 0) (hw8 : w1.toNat % 8 = 0) (hp8 : P.point.toNat % 8 = 0) (hne : (P.point, 24 * rs.length) ≠ (w1, 38400)) (pt : ElemsAt d0 P.point rs.length fun i ↦ rs.getD i 0)
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim} (hdr : drive (pl c.w (reg c.m0 .r8).toNat c.cl) c.sp c.pf = some (⟨y, keccakInstanceWeights s, rs, (List.range 1600).map f⟩, sp, pf))
    (H : FrAt k c P rw' T Q Eb w1 s y rs.length rs.length d0 sp pf f 9927 [] st) :
    Goes k s0 (fun st' ↦ st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧ ProveLayerPost c.rt c.N c.σ c.X c.lines pl c.w c.cl c.tb c.pdb c.sp c.pf c.os c.h c.m0 st'.data) st := by
  obtain ⟨lines, pv, σ, bl, A, hbl⟩ := H.at_
  refine leave hp he A fun st' h1 h2 h3 h4 R same ↦ .done ⟨h1, h2, post he R h3 h4 (hbl _ (by simp)) (hbl _ (by simp)) hr hne ho8 hw8 hp8 (H.res.same fun q _ ↦ same q) (fun i hi ↦ Rows.ElemAt.congr (H.out i hi) fun _ _ ↦ same _)
    (fun i hi ↦ Rows.ElemAt.congr (pt i hi) fun t ht ↦ (same _).trans (H.pt _ ⟨_, List.mem_singleton_self _, ?_⟩)) hdr⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_of_lt _ (by omega)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.finish
