module

public import ProverAsm.Bus.X64.Balance.Decompose.OMove
public import ProverAsm.Bus.X64.Balance.Decompose.OBits
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.LayoutTables.Kit
import NativeRustcX64.Hasher.Bytes

/-!
# `decompose_prove`'s owned blocks: to the owner's form

`cE_walk`: with `eq_hi` the code takes `forms[s][t]`, `t` the owner, which has a form (`own_lt`): region 8 the block, an input, and region 9 the form, in a block that the code allocated. `tab7_ok`: the nibble table
of the products' reduction is in place. `lw_words`: an element's words from its bytes.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)
open ProverAsm.Field.Lanes (tabVec)
open ProverAsm.Bus.X64.LayoutTables (load_of_bytes)

@[expose] public section

/-- A word's bytes loaded: the word. -/
theorem word_bytes_inv (x : BitVec 64) : BitVec.ofInt 64 (Int.ofBytes (LeanVM.Protocol.KeccakHash.wordBytes (.ofBitVec x))) = x := by
  have hb := Sym.ofBytes_byteOf x 0 8
  simp only [Nat.zero_add] at hb
  rw [NativeRustcX64.Hasher.wordBytes_ofBitVec, hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem word_bytes_inj {x y : BitVec 64} (h : LeanVM.Protocol.KeccakHash.wordBytes (.ofBitVec x) = LeanVM.Protocol.KeccakHash.wordBytes (.ofBitVec y)) : x = y := by
  rw [← word_bytes_inv x, h, word_bytes_inv]

/-- An element's words from its bytes. -/
theorem lw_words {x : E} {u0 u1 u2 : BitVec 64} (h : x.toBytes = wordsBytes [u0, u1, u2]) {l : Nat} (hl : l < 3) : lw x l = [u0, u1, u2].getD l 0 := by
  have hlen : ∀ w : UInt64, (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := fun w => by simp [LeanVM.Protocol.KeccakHash.wordBytes]
  have hw : x.toBytes = LeanVM.Protocol.KeccakHash.wordBytes (.ofBitVec u0) ++ LeanVM.Protocol.KeccakHash.wordBytes (.ofBitVec u1) ++ LeanVM.Protocol.KeccakHash.wordBytes (.ofBitVec u2) := by
    rw [h]; simp [wordsBytes]
  obtain ⟨h01, h2⟩ := List.append_inj hw (by simp [K.toBytes, hlen])
  obtain ⟨h0, h1⟩ := List.append_inj h01 (by simp [K.toBytes, hlen])
  have e0 := word_bytes_inj (x := (x.limb 0).lane.toBitVec) h0
  have e1 := word_bytes_inj (x := (x.limb 1).lane.toBitVec) h1
  have e2 := word_bytes_inj (x := (x.limb 2).lane.toBitVec) h2
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2

/-- The nibble table's words. -/
theorem nib_word : ∀ j : Fin 2, ∀ t : Fin 8, reduceNibbles[8 * j.val + t.val]? = some (Sym.byteOf (lane64 tabVec j.val) t.val) := by decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- A new region in a block handed out since the entry. -/
theorem RgOk.of_new (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {σ1 : RtState} {d : MachineData} {b : BitVec 64} {n : Nat} (hb : NewBlk (widen a σ0) m0 σ1 d b n) (hn : 0 < n) : RgOk σ0 S a m0 d.dmem b n true :=
  ⟨hb.1, hb.2.1, new_apartW h hS hb hn (r := 0) rfl, new_apartW h hS hb hn (r := 1) rfl, fun h => (Bool.noConfusion h), fun _ i hi => (newW_out h hS hb i hi).imp id Option.isNone_iff_eq_none.mp⟩

/-- The start's regions at a later cut. -/
theorem low_start {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own)) {ext ext' : List (Nat × Nat)}
    (hArs : A.rs = c0.rs ++ ext) (hAlab : A.labels = c0.labels) (hBrs : B.rs = c0.rs ++ ext') (hlow : ∀ r < 23, g' r = g r) :
    ∀ r, r < 7 → ∀ b2 n2, (B.regions g')[r]? = some (b2, n2) → (startRegions m0)[r]? = some (b2, n2) := fun r hr b2 n2 hb2 => by
  have hAreg : (B.regions g')[r]? = (A.regions g)[r]? := by
    rw [Cut.regions_get, Cut.regions_get, hArs, hBrs, List.getElem?_append_left (by rw [c0_rs]; exact hr), List.getElem?_append_left (by rw [c0_rs]; exact hr), c0_rs]
    interval_cases r <;> simp [hlow 17 (by decide), hlow 5 (by decide), hlow 18 (by decide), hlow 19 (by decide), hlow 20 (by decide), hlow 21 (by decide), hlow 22 (by decide)]
  rw [hAreg] at hb2
  have e := hb2
  rw [Cut.regions_get, hArs, List.getElem?_append_left (by rw [c0_rs]; exact hr), c0_rs] at e
  have hl : ∀ l, A.labels.lookup (gotLabel l) = c0.labels.lookup (gotLabel l) := fun _ => by rw [hAlab]
  interval_cases r <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
  · rw [base17 hA]; rfl
  · rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]; rfl
  · rw [got_base hA (l := "malloc") ((hl _).trans rfl) hb2]; rfl
  · rw [got_base hA (l := "free") ((hl _).trans rfl) hb2]; rfl
  · rw [got_base hA (l := "memcpy") ((hl _).trans rfl) hb2]; rfl
  · rw [got_base hA (l := "memset") ((hl _).trans rfl) hb2]; rfl
  · rw [got_base hA (l := "syscall") ((hl _).trans rfl) hb2]; rfl

/-- **Two new regions**, 8 an input (read-only), 9 in a block handed out since the entry (writable). -/
theorem fresh_two (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {B : Cut2} {j1 n1 j2 n2 : Nat} (hBrs : B.rs = c0.rs ++ [(140, 16), (j1, n1), (j2, n2)]) (hBro : B.ro = c0.ro ++ [7, 8]) (hBborn : B.born = [9])
    {g' : Nat → BitVec 64} {d : MachineData} (hlow : ∀ r, r < 7 → ∀ b2 n2, (B.regions g')[r]? = some (b2, n2) → (startRegions m0)[r]? = some (b2, n2)) (h140 : g' 140 = nibAt) (hin : InputsKept a m0 d.dmem)
    (h1 : ∀ i < n1, a.inputs (g' j1 + BitVec.ofNat 64 i)) (hw1 : NoWrap (g' j1) n1) (hn1 : 0 < n1) {σ1 : RtState} (h2 : NewBlk (widen a σ0) m0 σ1 d (g' j2) n2) (hn2 : 0 < n2) :
    Fresh2 m0 d (Quiet σ0 S a m0) B g' 8 := by
  have hreg : ∀ r, (B.regions g')[r]? = ((c0.rs ++ [(140, 16), (j1, n1), (j2, n2)])[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) := fun r => (Cut.regions_get B.toCut g' r).trans (by rw [hBrs])
  have e7 : (B.regions g')[7]? = some (g' 140, 16) := by rw [hreg, c0_rs]; rfl
  have e8 : (B.regions g')[8]? = some (g' j1, n1) := by rw [hreg, c0_rs]; rfl
  have e9 : (B.regions g')[9]? = some (g' j2, n2) := by rw [hreg, c0_rs]; rfl
  have hlt : ∀ r b n, (B.regions g')[r]? = some (b, n) → r < 10 := fun r b n hb => Classical.byContradiction fun hc => by
    rw [hreg, List.getElem?_eq_none (by rw [c0_rs]; simp; omega)] at hb; cases hb
  have hI := input_region h hS hn1 hw1 h1 hin
  have h98 : Apart (g' j2) n2 (g' j1) n1 := LayoutTables.apart_of_new hn2 (fun i hi => (h2.2.2 i hi).1) hn1 fun i hi =>
    ⟨(input_facts h (h1 i hi)).2.2, fun ho => input_srcW h (h1 i hi) (.inl ho)⟩
  have hro : ∀ r, 2 ≤ r → r < 9 → r ∈ B.ro := fun r h2 hr => by
    rw [hBro]
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · exact List.mem_append_left _ (c0_ro_got r h7 h2)
    · exact List.mem_append_right _ (by have : r = 7 ∨ r = 8 := by omega
                                        rcases this with rfl | rfl <;> decide)
  intro r hr b n hb
  have hr' : r = 8 ∨ r = 9 := by have := hlt r b n hb; omega
  rcases hr' with rfl | rfl
  · rw [e8] at hb
    cases hb
    refine ⟨hI.1, hI.2.1, fun r2 b2 n2' hne hb2 hro' => ?_, fun _ => hI.2.2.2.2, fun hb => absurd (hBborn ▸ hb) (by decide)⟩
    have hr2 : r2 ∉ B.ro := hro'.resolve_left (not_not.mpr (hro 8 (by decide) (by decide)))
    have : r2 = 0 ∨ r2 = 1 ∨ r2 = 9 := by
      have := hlt _ _ _ hb2
      by_cases h2 : 2 ≤ r2 ∧ r2 < 9
      · exact absurd (hro r2 h2.1 h2.2) hr2
      · omega
    rcases this with rfl | rfl | rfl
    · have := hlow 0 (by decide) _ _ hb2; cases this; exact hI.2.2.1
    · have := hlow 1 (by decide) _ _ hb2; cases this; exact hI.2.2.2.1
    · rw [e9] at hb2; cases hb2; exact Or.comm.mp h98
  · rw [e9] at hb
    cases hb
    refine ⟨h2.1, h2.2.1, fun r2 b2 n2' hne hb2 _ => ?_, fun hb => absurd (hBborn ▸ List.mem_singleton_self 9) hb, fun _ i hi => (newW_out h hS h2 i hi).imp id Option.isNone_iff_eq_none.mp⟩
    have hlt2 := hlt _ _ _ hb2
    rcases Nat.lt_or_ge r2 7 with h7 | h7
    · exact new_apartW h hS h2 hn2 (hlow r2 h7 _ _ hb2)
    · have : r2 = 7 ∨ r2 = 8 := by omega
      rcases this with rfl | rfl
      · rw [e7] at hb2
        cases hb2
        rw [h140]
        obtain ⟨-, hmap, -, -, -, -, hout⟩ := nib_facts h hS
        exact LayoutTables.apart_of_new hn2 (fun i hi => (h2.2.2 i hi).1) (by decide) fun i hi => ⟨hmap i hi, fun ho => ho.elim (fun ho => hout i hi (.inl ho)) fun hp => hout i hi (pb_out h hS hp)⟩
      · rw [e8] at hb2
        cases hb2
        exact h98

/-- **The nibble table** is in place at a cut of the blocks loop. -/
theorem tab7_ok (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s i ret : Nat} {blk : Sym} {extra : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write} {ro : List Nat} {al : List (Sym × Nat × Int)} {born : List Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (bCut s i blk extra regs words ro al born ret) P g st (rtRel (widen a σ0).own)) :
    VecOk ((bCut s i blk extra regs words ro al born ret).envAt k g st.data) tab7 tabVec := by
  have hb := (table_kept h hS hA (rest := (140, 16) :: extra) rfl rfl bCut_dirty nib_mem).1.1
  have hb7 : ((bCut s i blk extra regs words ro al born ret).envAt k g st.data).base 7 = nibAt := by
    refine (Env.base_eq (b := g 140) (n := 16) ?_).trans (bCut_nib hA)
    show ((bCut s i blk extra regs words ro al born ret).regions g)[7]? = _
    rw [Cut.regions_get, show (bCut s i blk extra regs words ro al born ret).rs = c0.rs ++ (140, 16) :: extra from rfl, c0_rs]
    rfl
  have hl : ∀ j < 2, ((bCut s i blk extra regs words ro al born ret).envAt k g st.data).load 7 (8 * j) 8 = lane64 tabVec j := fun j hj => by
    have hv : lane64 tabVec j = BitVec.ofNat 64 (lane64 tabVec j).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hv]
    refine load_of_bytes fun t ht => ?_
    rw [hb7, BitVec.add_assoc, ← BitVec.ofNat_add, ← hv]
    have h16 : 8 * j + t < reduceNibbles.length := by show _ < 16; omega
    exact (hb (8 * j + t) h16).trans ((List.getElem?_eq_getElem h16).symm.trans (nib_word ⟨j, hj⟩ ⟨t, ht⟩))
  intro j hj
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl
  · exact (hl 0 (by decide)).symm
  · exact (hl 1 (by decide)).symm

end

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (o : Origin)

/-- **At the owner's form** (`cFo s`), its address at ghost 108. -/
def PFo (s b : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a o s (oW a s b) fun r cs L g d => ((OwQ m0 a s b (acc0 a s b) r cs L g d ∧ (g 102).toNat = selLen a s b) ∧ HiQ a s b r g) ∧ g 108 = off (g (78 + s)) (72 * ownT a s b)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- The form's address. -/
theorem formAddr_eval {env : Env} {s t : Nat} (h : (env.vars 98).toNat = t) : (formAddr s).eval env = off (env.vars (78 + s)) (72 * t) := by
  show BinOp.apply .add .W64 (env.vars (78 + s)) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.vars 98) (BinOp.apply .mul .W64 (env.vars 98) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 8)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  have e : env.vars 98 = BitVec.ofNat 64 t := by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e, off, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (t + t * 8) * 8 = 72 * t by omega]

/-- **`cE s`'s walk**: to the owner's form. -/
theorem cE_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cE s) (PEq rt S σ0 m0 a o s b (acc0 a s b)) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cFo s) (PFo rt S σ0 m0 a o s b) g' st' (rtRel (widen a σ0).own)) st := by
  obtain ⟨-, hin, -, σ1, -, -, w, beta, zeta, -, -, -, hDS, -, -, cs, -, -, L, -, -, -, hB, -, -, ⟨-, hX⟩, ⟨⟨hbf, hown, h98, -⟩, -⟩, -⟩ := id hA.p
  have ht := own_lt h.bounded hs hown
  rw [show tableSpans.length = 6 from rfl] at ht
  have hbk := hbf.1
  have h85 : g 85 = off (sideBlocks m0 s).1 (40 * b) := by rw [hbf.2.2.1, (hDS.2.2.2.2.2.2.2.2.1 s hs).1]
  have hnb : NewBlk (widen a σ0) m0 σ1 st.data (off (g (78 + s)) (72 * ownT a s b)) 72 :=
    (hB.2 _ (List.mem_append_right _ (hX.form s hs))).2.1.sub (by show _ + _ ≤ 432; omega) (by decide)
  have hcond : (SBool.cmp .ult .W64 (.var 98) (.lit 6)).not.eval ((cE s).envAt k g st.data) = false := by
    show (!((low .W64 (g 98)).ult (low .W64 (BitVec.ofNat 64 6)))) = false
    rw [low_W64, low_W64, show (g 98).ult (BitVec.ofNat 64 6) = true from BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr (by rw [h98]; exact ht))]
    rfl
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsK (cE s).i (cE s).S = some
      [⟨[((SBool.cmp .ult .W64 (.var 98) (.lit 6)).not, true)], S0, .at 5409⟩, ⟨[((SBool.cmp .ult .W64 (.var 98) (.lit 6)).not, false)], S1, .at 5093⟩] →
      cEChk s S0 S1 = true → Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cFo s) (PFo rt S σ0 m0 a o s b) g' st' (rtRel (widen a σ0).own)) st := fun {S0 S1} hw hc => by
    simp only [cEChk, Bool.and_eq_true] at hc
    obtain ⟨-, c1⟩ := hc
    refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hc', _⟩ => absurd (hcond.symm.trans hc'.1) (by decide), fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
    have hws := leafOk_edge_ws c1
    have hwO : writesWithin S1 limO = true := by unfold writesWithin; rw [show S1.mem = _ from hws]; decide
    have gne : ∀ j, j ≠ 108 → gOf (σE s) ((cE s).envAt k g st.data) j = g j := fun j hj => gOf_ne (by simpa [σE] using hj)
    have e108 : gOf (σE s) ((cE s).envAt k g st.data) 108 = off (g (78 + s)) (72 * ownT a s b) := formAddr_eval (env := (cE s).envAt k g st.data) h98
    obtain ⟨he, hcov⟩ := edge_cov hA c1 (d' := st'.data)
    have hkm := hm.kept_ro hA.wf
    have hP' : PFo rt S σ0 m0 a o s b (gOf (σE s) ((cE s).envAt k g st.data)) st'.data :=
      psideO_leaf h hS (by omega) hA (region0 (c := cE s) rfl (base17 hA)) hA.p hm hwO (fun j hj => gne j (by omega))
        (oW_ghosts (gne 82 (by decide)) (gne 84 (by decide)) (gne 100 (by decide))) fun σ r cs L hDS hB hLk ⟨⟨hq, h102⟩, hhi⟩ => by
          have hJL : ∀ x ∈ jobsW g ++ L, x ∈ oW a s b g ++ L := fun x hx => (List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) fun hx => List.mem_append_right _ hx
          exact ⟨⟨⟨hq.keep hs (fun j hj => gne j (by omega)) (gne 93 (by decide)) (gne 98 (by decide)) (gne 99 (by decide)) (gne 101 (by decide)) (fun x hx => hB.nw x (hJL x hx)) fun q hq => hLk q (InBlk.mono hJL hq),
            by rw [gne 102 (by decide)]; exact h102⟩, fun l hl => by rw [gne (105 + l) (by omega)]; exact hhi l hl⟩, by rw [e108, gne (78 + s) (by omega)]⟩
    refine ⟨_, bq_core h hS hA hm (B := cFo s) (extra := [(85, 40), (108, 72)]) rfl rfl rfl hpc he (gne 17 (by decide)) ((gne 140 (by decide)).trans (bCut_nib hA)) (fun q hq => ?_) ?_ hcov hP'⟩
    · rw [List.mem_singleton] at hq
      subst hq
      show (formAddr s).eval ((cFo s).envAt k (gOf (σE s) ((cE s).envAt k g st.data)) st'.data) = ((cFo s).envAt k (gOf (σE s) ((cE s).envAt k g st.data)) st'.data).base 9 + BitVec.ofInt 64 0
      have h9 : ((cFo s).envAt k (gOf (σE s) ((cE s).envAt k g st.data)) st'.data).base 9 = gOf (σE s) ((cE s).envAt k g st.data) 108 := Env.base_eq (n := 72) (by
        show ((cFo s).regions _)[9]? = _
        rw [Cut.regions_get]; rfl)
      rw [h9, formAddr_eval (env := (cFo s).envAt k (gOf (σE s) ((cE s).envAt k g st.data)) st'.data) (show (gOf (σE s) ((cE s).envAt k g st.data) 98).toNat = ownT a s b by rw [gne 98 (by decide)]; exact h98), e108]
      show off (gOf (σE s) ((cE s).envAt k g st.data) (78 + s)) _ = _
      rw [gne (78 + s) (by omega)]
      exact (BitVec.add_zero _).symm
    · refine fresh_two h hS (B := cFo s) rfl rfl rfl (low_start hA (ext := [(140, 16)]) rfl rfl (ext' := [(140, 16), (85, 40), (108, 72)]) rfl fun r hr => gne r (by omega)) ((gne 140 (by decide)).trans (bCut_nib hA)) hP'.2.1
        (by rw [gne 85 (by decide), h85]; exact fun i hi => block_inputs h hs hbk hi) (by rw [gne 85 (by decide), h85]; exact block_nowrap h hs hbk) (by decide) (by rw [e108]; exact hnb.kept hkm) (by decide)
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cE0 w_cE0_ok
  · exact go w_cE1 w_cE1_ok
  · exact go w_cE2 w_cE2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
