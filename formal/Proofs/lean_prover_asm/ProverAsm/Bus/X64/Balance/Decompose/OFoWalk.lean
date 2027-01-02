module

public import ProverAsm.Bus.X64.Balance.Decompose.OFree
public import ProverAsm.Bus.X64.Balance.Decompose.Coords
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Edge

/-!
# `decompose_prove`'s owned blocks: from the form to its coordinates

`PC s b i`: at coordinate `i` (`cC s`), the owner's form with the constant and the first `i` coordinates; `PAc s b i`: after `accumulate_form` on it (`cAc s`). `cFo_walk`: the constant added, then the first
coordinate, or, for a block with none, the blocks loop's head, the selector's bits freed.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)
open ProverAsm.Commit.X64.Absorb (eq_apply)

@[expose] public section

/-- **`eq_hi`'s limbs and their sums** at ghosts 114 to 119, the form's address at 120. -/
def CoQ (a : BalanceArgs) (s b : Nat) (r : List E × E × List E) (g : Nat → BitVec 64) : Prop :=
  (g 114 = lw (eqHi a r s b) 0 ∧ g 115 = lw (eqHi a r s b) 1 ∧ g 116 = lw (eqHi a r s b) 2 ^^^ lw (eqHi a r s b) 0 ∧ g 117 = lw (eqHi a r s b) 2 ^^^ lw (eqHi a r s b) 1 ∧ g 118 = lw (eqHi a r s b) 2 ∧
    g 119 = lw (eqHi a r s b) 1 ^^^ lw (eqHi a r s b) 0) ∧ g 120 = off (g (78 + s)) (72 * ownT a s b)

/-- **Coordinate `i`** of the block, at ghost 112, its bytes and those after it at 113. -/
def CoP (m0 : MachineData) (a : BalanceArgs) (s b i : Nat) (g : Nat → BitVec 64) : Prop :=
  i < (blkOf a s b).coords.length ∧ (∃ p, NoWrap p (32 * (blkOf a s b).coords.length) ∧ (∀ d', InputsKept a m0 d' → CoordsAt d' p (blkOf a s b).coords) ∧ g 112 = off p (32 * i)) ∧
    g 113 = BitVec.ofNat 64 (32 * ((blkOf a s b).coords.length - i))

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (o : Origin)

/-- **At coordinate `i`** (`cC s`). -/
def PC (s b i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a o s (oW a s b) fun r cs L g d => ((OwQ m0 a s b (accO a s b i) r cs L g d ∧ (g 102).toNat = selLen a s b) ∧ CoQ a s b r g) ∧ CoP m0 a s b i g ∧ g 110 = off (g (59 + 7 * s)) (24 * i) ∧ g 111 + 1#64 = BitVec.ofNat 64 i

/-- **After `accumulate_form` on coordinate `i`** (`cAc s`). -/
def PAc (s b i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a o s (oW a s b) fun r cs L g d => ((OwQ m0 a s b (accO a s b (i + 1)) r cs L g d ∧ (g 102).toNat = selLen a s b) ∧ CoQ a s b r g) ∧ CoP m0 a s b i g ∧ g 121 = off (g (59 + 7 * s)) (24 * i + 16) ∧ g 111 = BitVec.ofNat 64 i

end

theorem sideW_len {w : List E} (hw : w.length = 16) {s : Nat} : (sideW w s).length = 16 := by
  unfold sideW
  split
  · decide
  · exact hw

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

omit [Host] in
/-- **`w`'s entry for coordinate `i`**, in a block handed out since the entry. -/
theorem w_new [Kraken.Labels] {w : List E} {beta : E} {zeta : List E} {σ : RtState} {g : Nat → BitVec 64} {d : MachineData} (hDS : DecStatic a (widen a σ0) m0 w beta zeta σ g d) {s i : Nat} (hs : s < 3) (hi : i < 16) :
    (sideW w s).length = 16 ∧ NewBlk (widen a σ0) m0 σ d (off (g (59 + 7 * s)) (24 * i)) 24 ∧ BytesAt d.dmem (off (g (59 + 7 * s)) (24 * i)) ((sideW w s).getD i 0).toBytes ∧ (g (60 + 7 * s)).toNat = 16 := by
  obtain ⟨-, -, -, -, -, -, -, hwl, hsd, -⟩ := hDS
  have hl := sideW_len (w := w) (s := s) (by rw [hwl]; rfl)
  obtain ⟨-, -, hE, hH, hc, -⟩ := hsd s hs
  rw [hl] at hH hc
  obtain ⟨K, hK, -, hnb⟩ := hH.resolve_left (by decide)
  refine ⟨hl, hnb.sub (by omega) (by decide), fun t ht => ?_, hc⟩
  have hx : (sideW w s).getD i 0 = (sideW w s)[i]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [E_toBytes_length] at ht
  have hfl := length_flatMap_toBytes (sideW w s)
  rw [off, off_off, hE.2 (24 * i + t) (by omega), ProverX64V3Clmul.Mle.MleEval.getElem_flatMap_toBytes (sideW w s) i t (by omega) ht]
  simp only [hx]

/-- **To coordinate `i`** (`cC s`): a leaf's edge there, its ghosts under `σ`. -/
theorem cC_edge (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own)) {s : Nat} {Sy : SState} {σ : List (Nat × Sym)} {wo : Option (List Write)} (hok : leafOk A (.edge (cC s) 8 (some σ) wo) ⟨[], Sy, .at 5161⟩ = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + 5161)) (hlow : ∀ r < 23, gOf σ (A.envAt k g st.data) r = g r) (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt)
    {σ1 : RtState} (hnb : NewBlk (widen a σ0) m0 σ1 st.data (gOf σ (A.envAt k g st.data) 110) 24) (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cC s) P' (gOf σ (A.envAt k g st.data)) st' (rtRel (widen a σ0).own) := by
  obtain ⟨he, hcov⟩ := edge_cov hA hok (d' := st'.data)
  have hk := hm.kept_ro hA.wf
  refine bq_core h hS hA hm (B := cC s) (extra := [(110, 24)]) (al := []) rfl rfl rfl hpc he (hlow 17 (by decide)) h140 (fun _ hq => nomatch hq) ?_ hcov hP
  refine fresh_rg h hS (B := cC s) (extra := [(110, 24)]) (ro := [8]) (bn := [8]) rfl rfl rfl (by decide) (fun r h8 h10 => ?_) ((hlow 17 (by decide)).trans (base17 hA)) ((hlow 5 (by decide)).trans (hA.fixed.regs .rdi)) h140 (hA.kept.trans hk) fun j hj => ?_
  · have : r = 8 := by simp at h10; omega
    subst this; decide
  · have : j = 0 := by simp at hj; omega
    subst this
    exact .of_new h hS (hnb.kept hk) (show 0 < 24 by decide)

/-- The block's coordinates, from its words in region 8 of `cFo s`. -/
theorem blk_coords (h : BalanceInputs rt S σ0 a m0) {s b : Nat} (hs : s < 3) (hb : b < (sideBlks a s).length) {d : DataMem} (hin : InputsKept a m0 d) {x : BitVec 64} (hx : x = off (sideBlocks m0 s).1 (40 * b)) :
    ∃ p, UsizeAt d (off x 8) p.toNat ∧ UsizeAt d (off x 16) (blkOf a s b).coords.length ∧ NoWrap p (32 * (blkOf a s b).coords.length) ∧ ∀ d', InputsKept a m0 d' → CoordsAt d' p (blkOf a s b).coords := by
  subst hx
  have hbk : blkOf a s b = (sideBlks a s)[b] := by rw [blkOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  rw [hbk]
  obtain ⟨⟨p, ⟨cap, -, h8, h16, -⟩, hpw, -⟩, -⟩ := (side_blocks h hs hin).2 b hb
  refine ⟨p, h8, h16, hpw, fun d' hd => ?_⟩
  obtain ⟨⟨q, ⟨-, -, q8, -⟩, -, hc⟩, -⟩ := (side_blocks h hs hd).2 b hb
  have hq8 : UsizeAt d (off (off (sideBlocks m0 s).1 (40 * b)) 8) q.toNat :=
    UsizeAt.of_eq q8 fun i hi => by
      have hi' := block_inputs h hs hb (i := 8 + i) (by omega)
      rw [← off_off] at hi'
      exact (hin _ hi').trans (hd _ hi').symm
  rw [BitVec.eq_of_toNat_eq (ProverAsm.Contract.Layout.usize_unique h8 hq8)]
  exact hc

/-- **`cFo s`'s walk**: the block's constant added to the form, then the first coordinate, or the blocks loop's head. -/
theorem cFo_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cFo s) (PFo rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cC s) (PC rt S σ0 m0 a o s b 0) g' st' (rtRel (widen a σ0).own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a o s b) g' st' (rtRel (widen a σ0).own)) st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨-, hin, -, σ1, -, -, w, beta, zeta, -, -, -, hDS, -, -, cs, -, -, L, -, -, -, hB, -, -, ⟨-, hX⟩, ⟨⟨⟨hbf, hown, h98, -⟩, h102⟩, -⟩, h108⟩ := id hA.p
  have hbk := hbf.1
  have ht := own_lt h.bounded hs hown
  rw [show tableSpans.length = 6 from rfl] at ht
  have h85 : g 85 = off (sideBlocks m0 s).1 (40 * b) := by rw [hbf.2.2.1, (hDS.2.2.2.2.2.2.2.2.1 s hs).1]
  obtain ⟨p, h8, h16, hpw, hco⟩ := blk_coords h hs hbk hin h85
  have hlen := own_len h.bounded hs hown
  have e8 : ((cFo s).regions g)[8]? = some (g 85, 40) := by rw [Cut.regions_get]; rfl
  have e9 : ((cFo s).regions g)[9]? = some (g 108, 72) := by rw [Cut.regions_get]; rfl
  have b8 : ((cFo s).envAt k g st.data).base 8 = g 85 := Env.base_eq e8
  have l8 : ((cFo s).envAt k g st.data).load 8 8 8 = p := (load8 b8 h8).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have l16 := load8 b8 h16
  have g85 : ((cFo s).envAt k g st.data).base 8 + BitVec.ofInt 64 0 = g 85 := by rw [b8]; exact BitVec.add_zero _
  have gH : ∀ j, gOf σH ((cFo s).envAt k g st.data) j = g j := fun j => by
    by_cases hj : j = 85
    · subst hj; exact g85
    · exact gOf_ne (by simpa [σH] using hj)
  have c0' : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 8 16 8) (.load 8 16 8)) (.lit 0)).eval ((cFo s).envAt k g st.data) = decide ((blkOf a s b).coords.length = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (((cFo s).envAt k g st.data).load 8 16 8) (((cFo s).envAt k g st.data).load 8 16 8)) (BitVec.ofNat 64 0) = _
    rw [eq_apply]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [l16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16.1]; rfl
  have c1' : (SBool.cmp .eq .W64 (.var 102) (.lit 0)).eval ((cFo s).envAt k g st.data) = decide (selLen a s b = 0) := by
    show CmpOp.apply .eq .W64 (g 102) (BitVec.ofNat 64 0) = _
    rw [eq_apply, h102]; rfl
  have hlast : (blkOf a s b).coords.length = 0 → ∀ r cs, accO a s b 0 r cs = blocksRun a r s cs (b + 1) := fun h0 r cs => by rw [← accO_last hbk hown, h0]
  have hwi : ∀ {Sy : SState} {ws : List Write}, Sy.mem = ws → (ws = cstW s ∨ ws = ⟨0, 0, 8, .retAddr⟩ :: cstW s ∨ ws = slotW 96 (formAddr s) :: cstW s) → writesWithin Sy limF = true := fun he hws => by
    have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    unfold writesWithin; rw [he]; rcases hws with rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl <;> decide
  have go : ∀ {S0 S1 S2 : SState}, run code jumpTargets cutsK (cFo s).i (cFo s).S = some
      [⟨[(.cmp .eq .W64 (.var 102) (.lit 0), true), (.cmp .eq .W64 (.bin .and .W64 (.load 8 16 8) (.load 8 16 8)) (.lit 0), true)], S0, .at 4871⟩,
        ⟨[(.cmp .eq .W64 (.var 102) (.lit 0), false), (.cmp .eq .W64 (.bin .and .W64 (.load 8 16 8) (.load 8 16 8)) (.lit 0), true)], S1, .call "free" 5227⟩,
        ⟨[(.cmp .eq .W64 (.bin .and .W64 (.load 8 16 8) (.load 8 16 8)) (.lit 0), false)], S2, .at 5161⟩] →
      cFChk s S0 S1 S2 = true → Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cC s) (PC rt S σ0 m0 a o s b 0) g' st' (rtRel (widen a σ0).own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a o s b) g' st' (rtRel (widen a σ0).own)) st := fun {S0 S1 S2} hw hc => by
    simp only [cFChk, Bool.and_eq_true] at hc
    obtain ⟨⟨k0, k1⟩, k2⟩ := hc
    refine At2.walk hp hA hw ⟨trivial, rfl, trivial, trivial⟩ ⟨fun st' ⟨hm, hc', hpc⟩ => .done _ (.inr ⟨_, plain_edge h hS hA k0 hm hpc (gH 17) ((gH 140).trans (bCut_nib hA)) ?_⟩), fun st1 hl => ?_, fun st' ⟨hm, hc', hpc⟩ => .done _ (.inl ?_), trivial⟩
    · have h0 : selLen a s b = 0 := of_decide_eq_true (c1'.symm.trans hc'.1)
      have h1 : (blkOf a s b).coords.length = 0 := of_decide_eq_true (c0'.symm.trans hc'.2.1)
      have hws := leafOk_edge_ws k0
      have := cFo_leaf h hS hs hA hm (hwi hws (.inl rfl)) (fun b' l t hl ht => cstW_bytes (w0 := ⟨0, 0, 8, .retAddr⟩) (.inl hws) hl ht) (g' := gOf σH ((cFo s).envAt k g st.data)) (fun j _ => gH j) (gH 100)
        (Q' := BlkFacts m0 a s b fun r cs => blocksRun a r s cs (b + 1)) fun r cs L L' _ _ _ _ hbf => by
          unfold BlkFacts at hbf ⊢
          rw [hlast h1] at hbf
          exact hbf
      rw [oW_none h0] at this
      exact this
    · have h0 : selLen a s b ≠ 0 := of_decide_eq_false (c1'.symm.trans hl.2.1.1)
      have h1 : (blkOf a s b).coords.length = 0 := of_decide_eq_true (c0'.symm.trans hl.2.1.2.1)
      have hws := leafOk_call_ws (c := cbFb s σH (cstW s)) rfl k1
      have hP1 := cFo_leaf h hS hs hA hl.1 (hwi hws (.inr (.inl rfl))) (fun b' l t hl ht => cstW_bytes (.inr ⟨hws, rfl⟩) hl ht) (g' := g) (fun _ _ => rfl) rfl (Q' := BlkFacts m0 a s b (accO a s b 0)) fun _ _ _ _ _ _ _ _ hbf => hbf
      refine Eventually.bind (bits_free h hSr hfree hs hA (ext := [(85, 40), (108, 72)]) rfl rfl (by simp [cFo, bCut]) (bCut_nib hA) (leafOk_callTo_conds.trans k1) hl rfl gH h0 (hlast h1) hP1 fun σ L hrt hB hF r b' n hr hb' t ht => ?_)
        fun st2 ⟨g', hB⟩ => (cFr_walk hp h hS hs hB).mono fun _ h => .inr h
      have hr9 : r = 8 ∨ r = 9 := by
        have : r < 10 := Classical.byContradiction fun hc => by
          rw [Cut.regions_get, show (cFo s).rs = c0.rs ++ [(140, 16), (85, 40), (108, 72)] from rfl, c0_rs, List.getElem?_eq_none (by simp; omega)] at hb'; cases hb'
        omega
      rcases hr9 with rfl | rfl
      · rw [e8] at hb'
        cases hb'
        rw [h85]
        have hi := block_inputs h hs hbk ht
        exact ⟨(input_ok h hrt hi).1, (input_ok h hrt hi).2, fun hx => input_srcW h hi (blk_byte hB hx.left).1⟩
      · rw [e9] at hb'
        cases hb'
        have hmem := hF s hs
        have hnb := (hB.2 _ (List.mem_append_right _ hmem)).2.1
        have hsub := hnb.sub (o := 72 * ownT a s b) (n' := 72) (by omega) (by decide)
        rw [h108]
        refine ⟨(new_ok h hsub ht).1, (new_ok h hsub ht).2, hB.not_left ?_⟩
        rw [off, off_off]
        exact inBlk_of hmem hnb.2.1 (by show _ < 432; omega)
    · have h1 : (blkOf a s b).coords.length ≠ 0 := of_decide_eq_false (c0'.symm.trans hc'.1)
      have hws := leafOk_edge_ws k2
      have gne : ∀ j, (j < 110 ∨ 120 < j) → j ≠ 85 → gOf (σC s) ((cFo s).envAt k g st.data) j = g j := fun j hj h5 => gOf_ne (by simp [σC]; omega)
      have gC85 : gOf (σC s) ((cFo s).envAt k g st.data) 85 = g 85 := g85
      have glt : ∀ j < 91, gOf (σC s) ((cFo s).envAt k g st.data) j = g j := fun j hj => by
        by_cases h5 : j = 85
        · subst h5; exact g85
        · exact gne j (by omega) h5
      have hx : ∀ i j, (xorS (.var i) (.var j)).eval ((cFo s).envAt k g st.data) = g i ^^^ g j := fun i j => by
        show BinOp.apply .xor .W64 (g i) (g j) = _
        simp only [BinOp.apply, low_W64, ext_W64]
      have hsv : (sv s 59).eval ((cFo s).envAt k g st.data) = g (59 + 7 * s) := by
        have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
        rcases this with rfl | rfl | rfl <;> rfl
      have e110 : gOf (σC s) ((cFo s).envAt k g st.data) 110 = off (g (59 + 7 * s)) (24 * 0) := by
        show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) ((sv s 59).eval ((cFo s).envAt k g st.data))) (BitVec.ofNat 64 16) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hsv, BitVec.add_comm, BitVec.add_sub_cancel]; exact (BitVec.add_zero _).symm
      have e120 : gOf (σC s) ((cFo s).envAt k g st.data) 120 = off (g (78 + s)) (72 * ownT a s b) := formAddr_eval (env := (cFo s).envAt k g st.data) h98
      have e113 : gOf (σC s) ((cFo s).envAt k g st.data) 113 = BitVec.ofNat 64 (32 * ((blkOf a s b).coords.length - 0)) := by
        show BinOp.apply .shl .W64 (((cFo s).envAt k g st.data).load 8 16 8) (BitVec.ofNat 64 5) = _
        rw [l16]
        have key : ∀ n : Fin 17, BinOp.apply .shl .W64 (BitVec.ofNat 64 n.val) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * (n.val - 0)) := by decide +kernel
        exact key ⟨_, by omega⟩
      refine ⟨_, cC_edge h hS hA k2 hm hpc (fun r hr => gne r (by omega) (by omega)) ((gne 140 (by omega) (by decide)).trans (bCut_nib hA)) (by rw [e110]; exact (w_new hDS hs (by decide)).2.1) ?_⟩
      refine cFo_leaf h hS hs hA hm (hwi hws (.inr (.inr rfl))) (fun b' l t hl ht => cstW_bytes (.inr ⟨hws, rfl⟩) hl ht) glt (gne 100 (by decide) (by decide)) fun r cs L L' hq h102 hhi h108 hbf => ⟨⟨⟨⟨hbf, hq.2.1, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ⟨by omega, ⟨p, hpw, hco, ?_⟩, e113⟩, ?_, ?_⟩
      · rw [gne 98 (by decide) (by decide)]; exact hq.2.2.1
      · rw [gne 93 (by decide) (by decide)]; exact hq.2.2.2.1
      · rw [gne 99 (by decide) (by decide)]; exact hq.2.2.2.2.1
      · rw [gne 101 (by decide) (by decide)]; exact hq.2.2.2.2.2
      · rw [gne 102 (by decide) (by decide)]; exact h102
      · have e0 : g 105 = lw (eqHi a r s b) 0 := hhi 0 (by decide)
        have e1 : g 106 = lw (eqHi a r s b) 1 := hhi 1 (by decide)
        have e2 : g 107 = lw (eqHi a r s b) 2 := hhi 2 (by decide)
        rw [← e0, ← e1, ← e2]
        exact ⟨rfl, rfl, hx 107 105, hx 107 106, rfl, hx 106 105⟩
      · rw [e120, glt (78 + s) (by omega)]
      · exact l8.trans (BitVec.add_zero _).symm
      · rw [e110, glt (59 + 7 * s) (by omega)]
      · show BitVec.ofNat 64 18446744073709551615 + 1#64 = _
        decide
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cF0 w_cF0_ok
  · exact go w_cF1 w_cF1_ok
  · exact go w_cF2 w_cF2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
