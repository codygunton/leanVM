module

public import ProverAsm.Bus.X64.Balance.Decompose.OFacts
public import ProverAsm.Bus.X64.Balance.Decompose.KClaimSlot
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Commit.X64.Absorb.Div

/-!
# `decompose_prove`'s owned blocks: the selector's bits' buffer

At the owner entry's column (`cOf s`) the code reads the table's first column and the block's offset (`cOf_vals`), and allocates the selector's `μ - κ` bits, 24 bytes each: none, and the buffer is dangling
(`sel_zero`); else `__rust_alloc` (`sel_alloc`) and, after it, the buffer or a refused allocation (`cA_walk`). `cOf_walk`: from `cOf s` to the buffer with no bits yet (`cSel s`, `PSel s b 0`) or to the exit of a
refused allocation, the answer of this call.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Contract.Prove.Cut (RefusedExit)
open ProverAsm.Commit.X64 (word_of_bytes)
open ProverAsm.Commit.X64.Absorb (eq_apply)

@[expose] public section

/-- A block's `κ` is below 64. -/
theorem kappa_lt {a : BalanceArgs} (hL : LayoutBounded a.L) {s b : Nat} (hs : s < 3) (hb : b < (sideBlks a s).length) : (blkOf a s b).kappa < 64 := by
  have hm : blkOf a s b ∈ sideBlks a s := by rw [blkOf_eq hb]; exact List.getElem_mem hb
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact (kappas_bounded hL (sidesOf a.L).1 (by simp)).1 _ hm
  · exact (kappas_bounded hL (sidesOf a.L).2.1 (by simp)).1 _ hm
  · exact (kappas_bounded hL (sidesOf a.L).2.2 (by simp)).1 _ hm

/-- A `usize` in a word. -/
theorem toNat_of_ofNat {x : BitVec 64} {v : Nat} (h : x = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) : x.toNat = v := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

/-- The bits' bytes. -/
theorem sel24_eval [Kraken.Labels] {env : Env} {n : Nat} (h : (selN.eval env).toNat = n) (hn : n ≤ 64) : (sel24.eval env).toNat = 24 * n := by
  have e : selN.eval env = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (selN.eval env) (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (selN.eval env) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, e]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

/-- **What the code reads at the owner entry's column**: `κ` in RBP's ghost, the table's first column and the block's offset in memory. -/
theorem cOf_vals (h : BalanceInputs rt S σ0 a m0) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cOf s) (POf rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own)) :
    b < (sideBlks a s).length ∧ (sideOwners a s).getD b none = some (ownT a s b, ownC a s b) ∧ (g 98).toNat = ownT a s b ∧ (g 93).toNat = (blkOf a s b).kappa ∧
      (((cOf s).envAt k g st.data).load 9 0 8).toNat = ownC a s b ∧ (selS.eval ((cOf s).envAt k g st.data)).toNat = blkSel a s b ∧
      ((cOf s).envAt k g st.data).base 8 = g 85 ∧ (selN.eval ((cOf s).envAt k g st.data)).toNat = selLen a s b ∧ selLen a s b ≤ 64 ∧
      (∀ i < 40, a.inputs (g 85 + BitVec.ofNat 64 i)) ∧ (∀ i < 8, a.inputs (g 133 + BitVec.ofNat 64 i)) ∧ g 97 = off (g (43 + 4 * s)) (8 * b) ∧ b < (sideLay a s).offsets.length := by
  obtain ⟨hin, σ, r, cs, L, -, -, hDS, hq⟩ := PSide.parts hA.p
  obtain ⟨hbf, hoff, t, c, hown, h98⟩ := hq
  obtain ⟨hzl, hkl, hmu⟩ := hbf.zeta h.bounded hs
  obtain ⟨hb, h81, h85, -, -, hbo, hent, -⟩ := hbf
  obtain ⟨-, -, h56, -, -, -, -, -, hsd, -⟩ := hDS
  obtain ⟨hX, -, -, -, -, -, hWo, -⟩ := hsd s hs
  have e8 : ((cOf s).envAt k g st.data).base 8 = g 85 := cut_base (n := 40) rfl
  have e9 : ((cOf s).envAt k g st.data).base 9 = g 133 := cut_base (n := 8) rfl
  have e10 : ((cOf s).envAt k g st.data).base 10 = g 97 := cut_base (n := 8) rfl
  have hoe := own_eq hown
  have hT : ownT a s b = t := by rw [ownT, hown]; rfl
  have hC : ownC a s b = c := by rw [ownC, hown]; rfl
  -- `κ`, the block's word
  have h93 : (g 93).toNat = (blkOf a s b).kappa := by
    have h85' : g 85 = off (sideBlocks m0 s).1 (40 * b) := by rw [h85, hX]
    obtain ⟨-, h24, -⟩ := (side_blocks h hs hin).2 b hb
    have hk := hA.m.known ⟨8, 24, 8, .var 93⟩ (List.mem_append_right _ (by simp [blkWs]))
    rw [e8, h85'] at hk
    have w1 := word_of_usizeAt h24
    have w2 := word_of_bytes (d := st.data.dmem) (a := off (off (sideBlocks m0 s).1 (40 * b)) 24) (x := g 93)
      fun i hi => by rw [off_off]; exact hk i hi
    rw [w2] at w1
    rw [blkOf_eq hb, w1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24.1]
  -- the column
  have h133 : g 133 = off (off (g 88) (24 * b)) 16 := by
    have hal := hA.m.aliases ownerAddr 9 (-16) rfl
    rw [e9] at hal
    change BinOp.apply .add .W64 (g 88) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 81)
      (BinOp.apply .mul .W64 (g 81) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = g 133 + BitVec.ofInt 64 (-16) at hal
    simp only [BinOp.apply, low_W64, ext_W64] at hal
    rw [off24 h81] at hal
    rw [hal, off, BitVec.add_assoc, show BitVec.ofInt 64 (-16) + BitVec.ofNat 64 16 = 0#64 by decide, BitVec.add_zero]
  have hwd : ∀ d, InputsKept a m0 d → UsizeAt d (g 133) c := fun d hd => by
    have ho := hent d hd b hbo
    have hown' := hown
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbo, Option.getD_some] at hown'
    rw [hown'] at ho
    rw [h133]
    exact ho.2.2
  have hi9 : ∀ i < 8, a.inputs (g 133 + BitVec.ofNat 64 i) := fun i hi => by
    refine inputs_words (m0 := m0) (n := 1) (fun j hj d hd => ⟨c, ?_⟩) (by omega)
    obtain rfl : j = 0 := by omega
    simpa using hwd d hd
  have h9 : ((cOf s).envAt k g st.data).load 9 0 8 = BitVec.ofNat 64 c := by
    refine load8 e9 ?_
    rw [off, BitVec.add_zero]
    exact hwd _ hin
  have hcl : c < 2 ^ 64 := (hwd _ hin).1
  -- the offset
  have h97 : g 97 = off (g (43 + 4 * s)) (8 * b) := by
    have hal := hA.m.aliases (offAddr s) 10 0 (by obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                                                  all_goals rfl)
    rw [e10, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
    rw [← hal]
    show BinOp.apply .add .W64 (g (43 + 4 * s)) (BinOp.apply .mul .W64 (g 81) (BitVec.ofNat 64 8)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show g 81 = BitVec.ofNat 64 b by rw [← h81, BitVec.ofNat_toNat, BitVec.setWidth_eq], off, ← BitVec.ofNat_mul, Nat.mul_comm b 8]
  have hu := hWo.2 b hoff
  have h10 : ((cOf s).envAt k g st.data).load 10 0 8 = BitVec.ofNat 64 ((sideLay a s).offsets.getD b 0) := by
    refine load8 e10 ?_
    rw [off, BitVec.add_zero, h97, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some]
    exact hu
  have h63 : (blkOf a s b).kappa < 64 := kappa_lt h.bounded hs hb
  have hN := selN_eval (env := (cOf s).envAt k g st.data) (g := g) rfl (h56.trans hzl) h93 hkl
  refine ⟨hb, hoe, by rw [hT]; exact h98, h93, by rw [h9, hC]; exact toNat_of_ofNat rfl hcl, ?_, e8, hN, by unfold selLen; omega, fun i hi => ?_,
    hi9, h97, hoff⟩
  show (BinOp.apply .shr .W64 (((cOf s).envAt k g st.data).load 10 0 8) (g 93)).toNat = _
  · rw [h10, show g 93 = BitVec.ofNat 64 (blkOf a s b).kappa by rw [← h93, BitVec.ofNat_toNat, BitVec.setWidth_eq], LeafFns.Mul.shr64 _ h63, BitVec.toNat_ushiftRight, blkSel,
    toNat_of_ofNat rfl (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff, Option.getD_some]; exact hu.1)]
  · rw [h85, hX]
    exact block_inputs h hs hb hi

/-- **A leaf into a cut of the blocks loop with no region of its own**, from its check: the facts there given. -/
theorem plain_edge (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own)) {cs : List (SBool × Bool)} {Sy : SState} {s i i' ret : Nat} {blk : Sym} {regs : List (Reg64 × Sym)} {words : List Write}
    {σ : List (Nat × Sym)} {wo : Option (List Write)} (hok : leafOk A (.edge (bCut s i blk [] regs words [] [] [] ret) 8 (some σ) wo) ⟨cs, Sy, .at i'⟩ = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + i)) (h17 : gOf σ (A.envAt k g st.data) 17 = g 17) (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (bCut s i blk [] regs words [] [] [] ret) P' (gOf σ (A.envAt k g st.data)) st' (rtRel (widen a σ0).own) := by
  obtain ⟨he, hcov⟩ := edge_cov hA hok (d' := st'.data)
  exact bq_core h hS hA hm (extra := []) (al := []) rfl rfl rfl hpc he h17 h140 (fun _ hq => nomatch hq) (fresh2_none (by show ((cD s).rs ++ [(140, 16)]).length ≤ 8; rw [List.length_append, show (cD s).rs = c0.rs from rfl, c0_rs]; decide)) hcov hP

/-- Under a ghost map, a ghost it does not set. -/
theorem gOf_ne {σ : List (Nat × Sym)} {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {j : Nat} (h : (σ.map (·.1)).contains j = false) : gOf σ (c.envAt k g d) j = g j :=
  sv_eval_of (fun q hq he => by
    have : (σ.map (·.1)).contains j = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q, hq, he⟩)
    rw [h] at this; cases this) _

/-- **No bits**: from `cOf s` with `μ = κ` to the dangling buffer. -/
theorem sel_zero (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cOf s) (POf rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own)) {Sy : SState}
    (hok : leafOk (cOf s) (.edge (cSel s) 8 (some σSel0) (some [⟨0, 712, 8, .lit 0⟩, ⟨0, 592, 8, .lit 8⟩, ⟨0, 240, 8, .load 9 0 8⟩])) ⟨[], Sy, .at 5026⟩ = true)
    (hm : Match ((cOf s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + 5026)) (h0 : selLen a s b = 0) :
    ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cSel s) (PSel rt S σ0 m0 a o s b 0) g' st' (rtRel (widen a σ0).own) := by
  obtain ⟨hb, hown, h98, h93, h9, hsel, e8, -, -, -⟩ := cOf_vals h hs hA
  have hws := leafOk_edge_ws hok
  have hw : writesWithin Sy limO = true := by unfold writesWithin; rw [hws]; decide
  set env := (cOf s).envAt k g st.data with henv
  have gne : ∀ j, j < 91 → gOf σSel0 env j = g j := fun j hj => by
    by_cases h85 : j = 85
    · subst h85
      show env.base 8 + BitVec.ofInt 64 0 = _
      rw [e8, BitVec.ofInt_ofNat, BitVec.add_zero]
    · exact gOf_ne (by simp [σSel0]; omega)
  refine ⟨_, plain_edge h hS hA hok hm hpc (gne 17 (by decide)) ((gOf_ne (by decide)).trans (bCut_nib hA)) ?_⟩
  refine psideO_leaf h hS (by omega) hA (region0 (c := cOf s) rfl (base17 hA)) hA.p hm hw (fun j hj => gne j (by omega))
    (by unfold oW selB; rw [ite_eq_left h0, List.append_nil]; exact jobsW_ghosts (gne 82 (by decide)) (gne 84 (by decide))) fun σ r cs L hDS hB hLk hq => ?_
  refine ⟨⟨blkFacts_keep hs gne hB.nw hLk hq.1, hown, ?_, ?_, h9, hsel⟩, by rw [h0]; rfl, by unfold NoWrap; exact (by decide : (BitVec.ofNat 64 8).toNat + 0 ≤ 2 ^ 64), fun i hi => absurd hi (by simp)⟩
  · rw [show gOf σSel0 env 98 = g 98 from gOf_ne (by decide)]; exact h98
  · rw [show gOf σSel0 env 93 = g 93 from gOf_ne (by decide)]; exact h93

/-- A call's ghosts with one result, RAX at ghost `r`: those of `σ` but it. -/
theorem gC_rax {σ : List (Nat × Sym)} {r j : Nat} (hj : r ≠ j) (env : Env) (d : MachineData) : gC σ [(.rax, r)] [] env d j = gOf σ env j := by
  have hnone : [((Reg64.rax : Reg64), r)].find? (fun q => q.2 == j) = none := by simp only [List.find?, beq_false_of_ne hj]
  unfold gC
  rw [hnone]
  rfl

/-- **The bytes of a cut's regions are none of the runtime's and off the callee's stack**: those the blocks loop's cuts share, and those from 8 on as given. -/
theorem regs_ok (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {B : Cut2} {ext : List (Nat × Nat)} (hBrs : B.rs = c0.rs ++ (140, 16) :: ext) (hlab : B.labels = c0.labels) (hborn : ∀ r ∈ B.born, 8 ≤ r)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H B P g st (rtRel (widen a σ0).own))
    (h140 : g 140 = nibAt) {σ : RtState} {d1 : MachineData} (hrt : RtAt rt (widen a σ0) m0 σ d1)
    (h8 : ∀ r b n, 8 ≤ r → (B.regions g)[r]? = some (b, n) → ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
  intro r b n hb i hi
  have hb' : (B.regions g)[r]? = some (b, n) := hb
  rcases Nat.lt_or_ge r 8 with h7 | h7
  · have hnb : r ∉ B.born := fun hr => by have := hborn r hr; omega
    have hq := hA.outer r b n hb' hnb i hi
    rcases Nat.lt_or_ge r 7 with h7' | h7'
    · rcases c0_reg h hA hBrs hlab h7' hb' with ⟨rfl, rfl, rfl⟩ | ⟨-, he⟩
      · obtain ⟨hm, hn, -⟩ := frame_entry h.toBalanceEntry hS hi
        exact ⟨entry_not_ownW hrt hm hn fun hp => hq (pb_out h hS hp), .inl rfl⟩
      · exact ⟨entry_not_ownW hrt (he i hi).1 (he i hi).2.1 fun hp => hq (pb_out h hS hp), .inr (he i hi).2.2⟩
    · obtain rfl : r = 7 := by omega
      rw [Cut.regions_get, show B.rs[7]? = some (140, 16) by rw [hBrs, c0_rs]; rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [h140] at hq ⊢
      obtain ⟨-, hmap, -⟩ := nib_facts h hS
      obtain ⟨hoffs, hown, -⟩ := h.regionsRo.entry (r := (nibAt, 16)) (List.mem_append_right _ nib_region)
      exact ⟨entry_not_ownW hrt (hmap i hi) (hown i hi) fun hp => hq (pb_out h hS hp), .inr (offStack_not_ret h.toBalanceEntry hoffs hi)⟩
  · exact (h8 r b n h7 hb' i hi).imp_right .inr

/-- An input's byte is none of the runtime's and off the stack. -/
theorem input_ok (h : BalanceInputs rt S σ0 a m0) {σ : RtState} {d1 : MachineData} (hrt : RtAt rt (widen a σ0) m0 σ d1) {p : BitVec 64} (hp : a.inputs p) : ¬σ.own p ∧ ¬scratchRet m0 S p :=
  have hi := input_facts h hp
  ⟨entry_not_ownW hrt hi.2.2 hi.1 fun hb => (pb_facts h hb).2.2.2.1 hp, hi.2.1⟩

/-- A byte of a block handed out since the entry likewise. -/
theorem new_ok (h : BalanceInputs rt S σ0 a m0) {σ : RtState} {d : MachineData} {b : BitVec 64} {n : Nat} (hb : NewBlk (widen a σ0) m0 σ d b n) {i : Nat} (hi : i < n) :
    ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i) :=
  ⟨(hb.2.2 i hi).2, fun hs => stack_srcW h hs (hb.2.2 i hi).1⟩

/-- **`__rust_alloc` of the selector's bits** (4915): from `cOf s` with `μ > κ`, after the call at `cA s`, the result at ghost 100; `POf s b` to `PA s b`. -/
theorem sel_alloc (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cOf s) (POf rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own)) {lf : Leaf} (hok : leafOk (cOf s) (.callTo (cbSa s)) lf = true) {st1 : MachineState}
    (hl : lf.Holds ((cOf s).envAt k g st.data) k st1) (hstop : lf.stop = .call rustAllocLabel 4916) (h0' : selLen a s b ≠ 0) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA s) (PA rt S σ0 m0 a o s b) g' st2 (rtRel (widen a σ0).own) ∧
      g' 100 = reg st2.data .rax ∧ CallAnswered rustAllocLabel st1 st2 (reg st2.data .rax)) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hb, hown, h98, h93, h9, hsel, e8, hN, hN64, hi8, hi9, h97, hoff⟩ := cOf_vals h hs hA
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hws : lf.S.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 168, 8, .lit 8⟩, ⟨0, 240, 8, .load 9 0 8⟩] := leafOk_call_ws (c := cbSa s) rfl hok
  have hσ := leafOk_call_sigma (c := cbSa s) rfl hok
  have hm := hl.1
  have h0 : (cOf s).rs[0]? = some (17, fsz + 72) := rfl
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hw : writesWithin lf.S limO = true := by unfold writesWithin; rw [hws]; decide
  set env := (cOf s).envAt k g st.data with henv
  set gs := gOf [(101, selS), (85, .ptr 8 0), (99, .load 9 0 8)] env with hgs
  have gne : ∀ j, j < 91 → gs j = g j := fun j hj => by
    by_cases h85 : j = 85
    · subst h85
      show env.base 8 + BitVec.ofInt 64 0 = _
      rw [e8, BitVec.ofInt_ofNat, BitVec.add_zero]
    · exact gOf_ne (by simp; omega)
  have hjw : jobsW gs = jobsW g := jobsW_ghosts (gne 82 (by decide)) (gne 84 (by decide))
  have hP1 : PSide rt S σ0 m0 a o s jobsW (OwQ m0 a s b (acc0 a s b)) gs st1.data :=
    psideO_leaf h hS (by omega) hA (region0 (c := cOf s) rfl (base17 hA)) hA.p hm hw (fun j hj => gne j (by omega)) hjw fun σ r cs L hDS hB hLk hq =>
      ⟨blkFacts_keep hs gne hB.nw hLk hq.1, hown, by rw [show gs 98 = g 98 from gOf_ne (by decide)]; exact h98, by rw [show gs 93 = g 93 from gOf_ne (by decide)]; exact h93, h9, hsel⟩
  obtain ⟨hdf1, hin1, hag1, σ, hPI⟩ := id hP1
  have hrt1 := hPI.1
  have hk01 := hPI.2.1.mem
  have hpos : 0 < 24 * selLen a s b := by omega
  have hrdi : (reg st1.data .rdi).toNat = 24 * selLen a s b := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (leafOk_call_arg hok (c := cbSa s) (v := sel24) (by simp [cbSa]))]
    exact sel24_eval hN hN64
  have hrsi : (reg st1.data .rsi).toNat = 8 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (leafOk_call_arg hok (c := cbSa s) (v := .lit 8) (by simp [cbSa]))]
    rfl
  have hpre : RtPre rt Sr σ st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ PowTwo (reg st1.data .rsi).toNat ∧ ProverAsm.Runtime.CallRule st1.data :=
    ⟨callee_rtPreW h hSr hrsp1 hk01 hrt1, by rw [hrdi]; exact hpos, by rw [hrsi]; exact ⟨3, rfl⟩, ProverAsm.Runtime.CallRule.of_sub h.toBalanceEntry.align hrsp1 (by decide) hdf1⟩
  have he : callEntry env lf.stop = some (Kraken.Labels.label! rustAllocLabel) := by rw [hstop]; rfl
  refine (eventually_reaches (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (Qc := fun m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat (fun p => p.toNat % (reg m .rsi).toNat = 0) Host.refuses) ∧ m'.df = false)
    (fun m hm => (hral σ m hm).mono fun _ h => .inl h) hpre
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := fun g d => PA rt S σ0 m0 a o s b g d ∧ g 100 = reg d .rax) (fun _ _ h => .inl h) fun st2 hq2 => ?_)).mono
    fun st2 h => h.1.elim (fun hB => ⟨_, ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, hB.frame, hB.outer, hB.born, hB.p.1⟩, hB.p.2,
      answered_of_leaf hl hstop h.2 hB.pc (by
        rw [hrsp1, show rspOf st2.data = _ from hB.m.regs .rsp (.ptr 0 8) rfl]
        show ((cA s).envAt k _ st2.data).base 0 + BitVec.ofInt 64 8 = _
        exact congrArg (· + BitVec.ofInt 64 8) (Env.base_eq (Balance.region0 hB rfl (d := st2.data))))⟩) False.elim
  obtain ⟨⟨σ', hpost, hres, hh⟩, hdf2⟩ := hq2
  replace hpost : RtPostGive rt Sr σ σ' (fun _ => False) (InBlk []) st1.data st2.data := give_mono hpost fun _ h => h.elim
  -- the leaf's regions: the block and its owner entry, inputs; the block's offset, of a block handed out
  have hregs := regs_ok h hS (B := cOf s) (ext := [(85, 40), (133, 8), (97, 8)]) rfl rfl (by simp [cOf, bCut]) hA (bCut_nib hA) hrt1 fun r b' n h8 hb' t ht => by
    obtain ⟨-, -, w, beta, zeta, -, -, -, hDS, -⟩ := hPI
    rw [cOf_regions] at hb'
    have hr11 : r < 11 := Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by simp; omega)] at hb'; cases hb'
    obtain rfl | rfl | rfl : r = 8 ∨ r = 9 ∨ r = 10 := by omega
    all_goals
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
    · exact input_ok h hrt1 (hi8 t ht)
    · exact input_ok h hrt1 (hi9 t ht)
    · obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
      obtain ⟨-, -, -, -, -, -, -, hHo, -⟩ := hsd s hs
      have hoff' : 8 * (sideLay a s).offsets.length ≠ 0 := by omega
      obtain ⟨K, hK, -, hnb⟩ := hHo.resolve_left hoff'
      rw [gne _ (by omega)] at hnb
      rw [h97]
      exact new_ok h (hnb.sub (o := 8 * b) (n' := 8) (by show 8 * b + 8 ≤ K; have := hK; unfold sideLay at hoff; omega) (by decide)) ht
  have hcall := rt_call_eff_mixW (B := cA s) (g' := (cbSa s).ghosts (cOf s) lf.S env st2.data)
    (p := 8) h hSr hA h0 hrsp1 hk1 hrt1 hpost (Gx := fun _ => False) (clim := []) (fun _ hq => hq.elim)
    (fun _ hq => hq.elim) (fun _ hq => not_inBlk_nil hq) (fun _ _ _ _ _ _ hc => hc) hregs
  -- the ghosts after the call: 100 the result, the others the leaf's
  set g' := (cbSa s).ghosts (cOf s) lf.S env st2.data with hg'
  have gv : g' = gC [(101, selS), (85, .ptr 8 0), (99, .load 9 0 8)] [(.rax, 100)] [] env st2.data := by
    rw [hg']
    show gC (sigmaOf (cOf s) (cbSa s).B lf.S (exOf (cbSa s).res (cbSa s).resM)) (cbSa s).res (cbSa s).resM _ _ = _
    rw [hσ]
    rfl
  have gn' : ∀ i, i ≠ 100 → g' i = gs i := fun i hi => by rw [gv]; exact gC_rax (Ne.symm hi) _ _
  have g100 : g' 100 = reg st2.data .rax := by rw [gv]; exact gC_res _ 100 _ _
  have h140 : g' 140 = nibAt := (gn' 140 (by decide)).trans ((gOf_ne (by decide)).trans (bCut_nib hA))
  have hab := bCut_ab h hS (B := cA s) (extra := []) (al := []) (g' := g') (k := k) (d := st2.data) rfl rfl rfl ((gn' 17 (by decide)).trans ((gne 17 (by decide)).trans (base17 hA))) h140 (fun _ hq => nomatch hq)
  refine ⟨hcall, fun q hq => by simp [cbSa] at hq, fresh2_none (by show ((cD s).rs ++ [(140, 16)]).length ≤ 8; rw [List.length_append, show (cD s).rs = c0.rs from rfl, c0_rs]; decide), hab.1, hab.2, ?_, g100⟩
  by_cases hz0 : reg st2.data .rax = 0
  · exact .inl ⟨g100.trans hz0, (hres.resolve_right fun h => h.1 hz0).2.2⟩
  rcases hres with ⟨hz', -⟩ | ⟨-, hhd, -, hlive⟩
  · exact absurd hz' hz0
  rw [hrdi] at hhd hlive
  have hpt : selB a s b g' = [(reg st2.data .rax, 24 * selLen a s b)] := by rw [selB, ite_eq_right h0', g100]
  have hjw' : jobsW g' = jobsW gs := jobsW_ghosts (gn' 82 (by decide)) (gn' 84 (by decide))
  have hcw : claimsW g' = claimsW gs := claimsW_ghosts (gn' 34 (by decide)) (gn' 35 (by decide))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, L1, -, -, -, hB1, -⟩ := id hPI
  have hsrc0 := (hhd.2.2 0 hpos).1
  rw [BitVec.add_zero] at hsrc0
  refine .inr ⟨by rw [g100]; exact hz0, PSideG.call h hSr (by omega) hPI hin1 hag1 hdf2 hrsp1 hpost hh (X := []) (W' := oW a s b) (C' := claimsW)
    (fun _ hx => nomatch hx) (fun _ hq => hq.elim) (fun _ hq => hq.elim)
    (fun x hx _ => by rw [hlive]; exact List.mem_cons_of_mem _ hx) (fun x hx => ?_) ?_ ?_ (fun i hi _ _ _ => gn' i (by omega)) ?_
    (fun cs L hB hLk hC hE => hE.stay hB hLk (fun _ _ => not_inBlk_nil) hC (fun _ _ => gn' _ (by omega)) (gn' 35 (by decide))) ?_⟩
  · rw [hlive] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr fun i hi => (hhd.2.2 i hi).1.imp_right fun hc => hc.imp_right False.elim
    · exact .inl hx
  · rw [oW, hpt, hjw', hcw]
    exact nodup_insert hB1 (hsrc0.imp_right fun hc => hc.elim id False.elim)
  · intro x hx
    rw [oW, hpt, hjw', hcw, List.mem_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact .inl ⟨List.mem_append_left _ hx, fun h => nomatch h⟩
    · refine .inr ⟨hpos, by rw [hlive]; exact List.mem_cons_self, fun i hi => ?_⟩
      exact ((hhd.2.2 i hi).1.imp_right fun hc => hc.imp_right False.elim)
    · exact .inl ⟨List.mem_append_right _ hx, fun h => nomatch h⟩
  · intro cs L hB hLk hC
    rw [hcw]
    exact (ClaimsInP.keep hB.right_mid.nw (fun q hq => hLk q (by rw [List.append_assoc]; exact hq.right)
      fun hx => not_inBlk_nil hx) (fun _ h => List.mem_append_right _ h) hC).ghosts
      (gn' 34 (by decide)) (gn' 35 (by decide)) (gn' 36 (by decide))
  · intro r cs L _ hB hLk hq
    exact hq.keep hs (fun j hj => gn' j (by omega)) (gn' 93 (by decide)) (gn' 98 (by decide)) (gn' 99 (by decide)) (gn' 101 (by decide)) hB.drop_mid.nw fun q hq => hLk q (InBlk.mono (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ hx) hq) not_inBlk_nil

/-- **After the allocation**: the buffer with no bits yet, or the exit of a refused allocation. -/
theorem cA_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cA s) (PA rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cSel s) (PSel rt S σ0 m0 a o s b 0) g' st' (rtRel (widen a σ0).own)) ∨
      (RefusedExit st' ∧ Reaches st st' ∧ g 100 = 0)) st := by
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsK (cA s).i (cA s).S = some
      [⟨[((SBool.cmp .eq .W64 (.bin .and .W64 (.var 100) (.var 100)) (.lit 0)).not, true)], S0, .at 5026⟩, ⟨[((SBool.cmp .eq .W64 (.bin .and .W64 (.var 100) (.var 100)) (.lit 0)).not, false)], S1, .at 5357⟩] →
      cAChk s S0 S1 = true → Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cSel s) (PSel rt S σ0 m0 a o s b 0) g' st' (rtRel (widen a σ0).own)) ∨
        (RefusedExit st' ∧ Reaches st st' ∧ g 100 = 0)) st := fun {S0 S1} hw hc => by
    simp only [cAChk, Bool.and_eq_true] at hc
    obtain ⟨⟨cS, cR⟩, cM⟩ := hc
    have hz : ∀ {v : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 100) (.var 100)) (.lit 0)).not.eval ((cA s).envAt k g st.data) = v → (!decide (g 100 = 0)) = v := fun he => by
      rw [← he]; show _ = !(SBool.eval _ _); rw [test0_eval]; rfl
    refine At2.walkReach hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc', hpc⟩ _ => .done _ (.inl ?_), fun st' ⟨hm, hc', hpc⟩ hr1 => ?_, trivial⟩
    · have hne : g 100 ≠ 0 := by simpa using hz hc'.1
      have hP := (hA.p.resolve_left fun h => hne h.1).2
      have hws := leafOk_edge_ws cS
      have hw : writesWithin S0 limO = true := by unfold writesWithin; rw [hws]; decide
      have gne : ∀ j, j ≠ 102 → gOf [(102, selN)] ((cA s).envAt k g st.data) j = g j := fun j hj => gOf_ne (by simpa using hj)
      refine ⟨_, plain_edge h hS hA cS hm hpc (gne 17 (by decide)) ((gne 140 (by decide)).trans (bCut_nib hA)) ?_⟩
      refine psideO_leaf h hS (by omega) hA (region0 (c := cA s) rfl (base17 hA)) hP hm hw (fun j hj => gne j (by omega))
        (oW_ghosts (gne 82 (by decide)) (gne 84 (by decide)) (gne 100 (by decide))) fun σ r cs L hDS hB hLk hq => ?_
      have hsub : ∀ x ∈ jobsW g ++ L, x ∈ oW a s b g ++ L := fun x hx => (List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) fun hx => List.mem_append_right _ hx
      obtain ⟨hzl, hkl, -⟩ := hq.1.zeta h.bounded hs
      refine ⟨hq.keep hs (fun j hj => gne j (by omega)) (gne 93 (by decide)) (gne 98 (by decide)) (gne 99 (by decide)) (gne 101 (by decide)) (fun x hx => hB.nw x (hsub x hx)) fun q hq => hLk q (InBlk.mono hsub hq),
        selN_eval (env := (cA s).envAt k g st.data) (g := g) rfl (hDS.2.2.1.trans hzl) hq.2.2.2.1 hkl, ?_⟩
      exact ⟨by have := (gOf [(102, selN)] ((cA s).envAt k g st.data) 100).isLt; unfold NoWrap; simp; omega, fun i hi => absurd hi (by simp)⟩
    · have hrsp : S1.reg .rsp = some (.ptr 0 8) := by
        unfold leafOk at cR
        simp only [Bool.and_eq_true, beq_iff_eq] at cR
        exact cR.2
      have h0 : g 100 = 0 := by simpa using hz hc'.1
      have hb0 := Balance.region0 hA (c := cA s) rfl (d := st.data)
      have h8 : ∀ t < 8, st'.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (168 + t)) = some (Sym.byteOf 8#64 t) := fun t ht => by
        rw [hm.mem 0 _ _ hb0 (168 + t) (by have : fsz = 2464 := rfl; omega), beq_iff_eq.mp cM]
        have hk := hA.m.known ⟨0, 168, 8, .lit 8⟩ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) t ht
        rw [Env.base_eq hb0] at hk
        have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
        refine Eq.trans ?_ hk
        rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact (refused_at hp hA wStop5357 (.inr ⟨wStop5357_rdi, h8⟩) rfl hm hrsp hpc (hA.p.resolve_right fun h => h.1 h0).2).mono fun _ h => .inr ⟨h.1, hr1.trans h.2, h0⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cA0 w_cA0_ok
  · exact go w_cA1 w_cA1_ok
  · exact go w_cA2 w_cA2_ok

/-- **A refused `__rust_alloc` returning at directive `i`**: on a run from `st` the call answered `0` there, and the run went on to the exit of a refused allocation. -/
def AllocRef (k i : Nat) (st st' : MachineState) : Prop := RefusedExit st' ∧ ∃ r, CallAnswered rustAllocLabel st r 0 ∧ r.pc = Host.addrOf (k + i) ∧ Reaches r st'

omit [Host] in
/-- **The bits' bytes tested**: none exactly for no bits. -/
theorem sel24_zero [Kraken.Labels] {env : Env} {n : Nat} (h : (selN.eval env).toNat = n) (hn : n ≤ 64) : (SBool.cmp .eq .W64 sel24 (.lit 0)).eval env = decide (n = 0) := by
  have e := sel24_eval h hn
  simp only [SBool.eval, eq_apply]
  refine decide_eq_decide.mpr ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hx] at e; have : (0 : Nat) = 24 * n := e; omega
  · rw [e, hx]; rfl

/-- **`cOf s`'s walk**: to the selector's bits' buffer with no bits yet, or a refused allocation. -/
theorem cOf_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cOf s) (POf rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cSel s) (PSel rt S σ0 m0 a o s b 0) g' st' (rtRel (widen a σ0).own)) ∨ AllocRef k 4916 st st') st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨-, -, -, -, -, -, -, hN, hN64, -⟩ := cOf_vals h hs hA
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsK (cOf s).i (cOf s).S = some
      [⟨[(SBool.cmp .eq .W64 sel24 (.lit 0), true)], S0, .at 5026⟩, ⟨[(SBool.cmp .eq .W64 sel24 (.lit 0), false)], S1, .call rustAllocLabel 4916⟩] →
      cOfChk s S0 S1 = true → Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cSel s) (PSel rt S σ0 m0 a o s b 0) g' st' (rtRel (widen a σ0).own)) ∨
        AllocRef k 4916 st st') st := fun {S0 S1} hw hc => by
    simp only [cOfChk, Bool.and_eq_true] at hc
    obtain ⟨c0, c1⟩ := hc
    refine At2.walkReach hp hA hw ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc', hpc⟩ _ => .done _ (.inl ?_), fun st1 hl hr1 => ?_, trivial⟩
    · exact sel_zero h hS hs hA c0 hm hpc (of_decide_eq_true ((sel24_zero hN hN64).symm.trans hc'.1))
    · refine Eventually.bind (sel_alloc h hSr hral hs hA (leafOk_callTo_conds.trans c1) hl rfl (of_decide_eq_false ((sel24_zero hN hN64).symm.trans hl.2.1.1))) fun st2 ⟨g', hB, e, ans⟩ => ?_
      refine (cA_walk hp h hS hs hB).mono fun st3 hx => hx.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, st2, ?_, hB.pc, h2⟩
      rw [e] at h3
      rw [h3] at ans
      exact ans.pre hr1
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cOf0 w_cOf0_ok
  · exact go w_cOf1 w_cOf1_ok
  · exact go w_cOf2 w_cOf2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
