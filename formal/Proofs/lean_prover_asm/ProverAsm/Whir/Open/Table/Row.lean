module

public import ProverAsm.Whir.Open.Table.Start
public import ProverAsm.Whir.Open.Table.RowWalks
public import ProverAsm.Whir.Open.Table.RowModel
import all ProverAsm.Whir.Open.Table.RowWalks
import ProverAsm.Whir.Open.Claims.NewPattern
import ProverAsm.Whir.Open.Claims.Scale
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.X64.FoldRows.Out
import ProverAsm.Heavy

/-!
# The claims' elements of a row (x86-64)

`claims_row`: from directive 3658, the head of row `l` (`AtRow`), to 3680: the row's first elements are the lanes' factors of the claims (`InRow`). `Rows` is what all cuts of the rows' loop have: the terms, the first `u` elements, the kept registers.
`Rows.stay` is a leaf that writes the frame, `Rows.put` one that writes element `u`.
-/

namespace ProverAsm.Whir.Open.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen ProverAsm.Whir.Open.RingTerms
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Whir.Open.Claims (go_reg go_word go_word' eqN ultN range_ex off_inj)
open ProverAsm.Field.Lanes (lw0 lw1 lw2)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks openBasis openLanes

@[expose] public section

/-- The words of the rows' loop, with the two buffers. -/
def loopW (a : OpenArgs) (tp q lp : BitVec 64) : List (Nat × Nat) := (11872, lp.toNat) :: (5328, q.toNat) :: rowWords a tp q lp

/-- **The rows' loop, everywhere**: the first `u` elements of the table are there. `ws`: the words that are kept. -/
structure Rows [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (tp : BitVec 64) (ws : List (Nat × Nat)) (u : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(tp, 24 * cellCount a)] (openBasis a).terms (openLanes a).toList ws m
  cells : Cells a tp u m.dmem
  align : tp.toNat % 8 = 0
  r12 : reg m .r12 = 1
  mm0 : Target.Lanes m .mm0 0 0

/-- **In row `l`**, with its first elements. -/
structure InRow [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (tp q lp : BitVec 64) (l u : Nat) (m : MachineData) : Prop where
  rows : Rows rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp (loopW a tp q lp) u m
  rbx : reg m .rbx = BitVec.ofNat 64 ((64 - l) * rowLen a)
  r9 : reg m .r9 = BitVec.ofNat 64 (openLanes a).size
  r10 : reg m .r10 = lp
  r11 : reg m .r11 = BitVec.ofNat 64 l
  r14 : reg m .r14 = off tp (24 * (rowLen a * l))
  r15 : reg m .r15 = a.stackVec

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {tp q lp : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {ws ws' : List (Nat × Nat)} {l u c : Nat} {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf}

local notation "Rows'" => Rows rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp
local notation "InRow'" => InRow rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp q lp

/-! ## The parts -/

/-- The lanes' factors, at the buffer that a word names. -/
theorem lanes_at (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F ws m) (h : OfrWord m0 11872 lp.toNat m) : VecOfAt m.dmem (ofr m0 11864) lp 24 8 (EAt m.dmem) F := by
  obtain ⟨p, hv⟩ := B.lanes
  have h1 := (wordAt_of_usizeAt hv.2.1).2
  rw [ofr_off] at h1
  rwa [BitVec.eq_of_toNat_eq (h1.symm.trans h.2)] at hv

/-- The rings, at the buffer that a word names. -/
theorem rings_at (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F ws m) (h : OfrWord m0 5328 q.toNat m) : VecOfAt m.dmem (ofr m0 5320) q 120 8 (RingAt m.dmem) Te.rings := by
  obtain ⟨p, hv⟩ := B.terms.2.2.2.1
  rw [ofr_off] at hv
  have h1 := (wordAt_of_usizeAt hv.2.1).2
  rw [ofr_off] at h1
  rwa [BitVec.eq_of_toNat_eq (h1.symm.trans h.2)] at hv

theorem lanes_size (h : 16 ≤ a.μ) : (openLanes a).size = 64 * (a.rest.length + 1) := by
  have h1 := (Claims.after_sizes (a := a) h (Nat.le_refl _)).lanes
  rw [Claims.claimsAfter_all] at h1
  rw [openLanes_eq, (extendTable_getD _ _).1, h1, ringLane_length h]
  omega

/-- **One of the lanes' factors**, as a region with its words, and its block. -/
theorem lane_word (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te (openLanes a).toList ws m) (h : OfrWord m0 11872 lp.toNat m) {i : Nat} (hi : i < (openLanes a).size) :
    Seen S m0 16 m.dmem (off lp (24 * i), 24) ∧ (∀ j : Fin 3, WordAt m.dmem (off lp (24 * i) + BitVec.ofNat 64 (8 * j.val)) 8 (((openLanes a).getD i 0).limb j).lane.toBitVec.toNat) ∧
      ∃ b ∈ own, b ∉ x ∧ (∀ p, InRange (off lp (24 * i)) 24 p → InRange b.1 b.2 p) ∧ b ∈ vecBlock m.dmem (ofr m0 11864) 24 := by
  have hv := lanes_at B h
  have hh : ∀ b ∈ vecBlock m.dmem (ofr m0 11864) 24, b ∈ own ∧ b ∉ x := fun b hb ↦ B.held (List.mem_append_right _ hb)
  have hi' : i < (openLanes a).toList.length := by rwa [Array.length_toList]
  obtain ⟨b, hb, h1, h2, hs⟩ := elem_seen E B.mid.kept hv (fun b hb ↦ (hh b hb).1) hi' (by decide)
  have hel := hv.2.2.2.2.2.2 _ hi'
  have hg : (openLanes a).toList[i] = (openLanes a).getD i 0 := by simp [Array.getD_eq_getD_getElem?, hi]
  rw [hg] at hel
  have hes : EsAt m.dmem (off lp (24 * i)) [(openLanes a).getD i 0] := ⟨hs.noWrap, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hel⟩
  refine ⟨hs, fun j ↦ ?_, b, (hh b hb).1, (hh b hb).2, fun p hp ↦ ?_, hb⟩
  · have := Target.es_word hes (i := 0) (by simp) j
    rwa [Nat.mul_zero, Nat.zero_add] at this
  · obtain ⟨t, ht, rfl⟩ := range_ex hp
    rw [h1, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)

/-- **Element `u` of the table**, as a region, and a region of a held block that is not the table's is off it. -/
theorem cell_seen (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (R : Rows' ws u m) (hu : u < cellCount a) : Seen S m0 16 m.dmem (off tp (24 * u), 24) ∧ (tp, 24 * cellCount a) ∈ own ∧
    ∀ b ∈ own, b ∉ [(tp, 24 * cellCount a)] → ∀ r n, 0 < n → NoWrap r n → (∀ p, InRange r n p → InRange b.1 b.2 p) → Apart r n (off tp (24 * u)) 24 := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hto : (tp, 24 * cellCount a) ∈ own := R.built.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hs := clr_own E (kept_clr E.home (by omega) R.built.mid.kept) hto (o := 24 * u) (n := 24) (by simp only; omega) (by decide)
  refine ⟨hs, hto, fun b hb hx r n h0 hw hr ↦ Fragment.apart_of_disjoint h0 (by decide) hw hs.noWrap fun p h1 h2 ↦ hx ?_⟩
  obtain ⟨t, ht, rfl⟩ := range_ex h2
  have h3 : InRange tp (24 * cellCount a) (off tp (24 * u) + BitVec.ofNat 64 t) := by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  exact List.mem_singleton.mpr (own_eq R.built.mid.kept hb hto (hr _ h1) h3)

/-- **A leaf that writes the frame only.** -/
theorem Rows.stay (R : Rows' ws u m) (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] A g lf m m') (lim : List (Nat × Nat × Nat)) (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))) (hw : writesWithin lf.S lim = true)
    (hf : frameOnly lim = true) (hL : keepsAll (frOf lim) = true) (hm : keepsWords (frOf lim) ws' = true) (hs : ∀ w ∈ ws', w ∈ ws) (r12 : reg m' .r12 = 1) (mm0 : Target.Lanes m' .mm0 0 0) : Rows' ws' u m' := by
  have hto : (tp, 24 * cellCount a) ∈ own := R.built.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) lim hsp (Nat.add_comm _ _) hw (frame_writes hf)
  refine ⟨R.built.leaf hK (fun _ hb ↦ (nomatch hb)) lim hsp hw (frame_writes hf) hL hm hs, fun i hi ↦ eAt_keep (fun t ht ↦ ?_) (R.cells i hi), R.align, r12, mm0⟩
  refine k2.held _ (List.mem_filter.mpr ⟨hto, rfl⟩) _ ?_
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt' (by simp only; omega)

/-- **A leaf that writes element `u`**, its region `r`. -/
theorem Rows.put (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (R : Rows' ws u m) (hu : u < cellCount a) (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(tp, 24 * cellCount a)] A g lf m m') (r : Nat) (h0 : r ≠ 0)
    (hr : (A.regions g)[r]? = some (off tp (24 * u), 24)) (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int))) (hw : writesWithin lf.S [(r, 0, 24)] = true) (hk : keepsWords [] ws = true) (hnew : EAt m'.dmem (off tp (24 * u)) ((openBasis a).a.getD u 0))
    (r12 : reg m' .r12 = 1) (mm0 : Target.Lanes m' .mm0 0 0) : Rows' ws (u + 1) m' := by
  have hto : (tp, 24 * cellCount a) ∈ own := R.built.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hlt := own_live R.built.mid.kept hto
  simp only at hlt
  have hW : WritesIn A g [(tp, 24 * cellCount a)] [(r, 0, 24)] := fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    refine .inr ⟨h0, fun b' n hb' ↦ ?_⟩
    rw [hr] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    refine ⟨Nat.le_refl _, _, List.mem_cons_self, fun p hp ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := range_ex hp
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have hfr : frOf [(r, 0, 24)] = [] := by simp [frOf, h0]
  obtain ⟨-, -, k3⟩ := hK (o := 8) (f' := openFrame) _ hsp (Nat.add_comm _ _) hw hW
  refine ⟨R.built.leaf hK (fun _ h ↦ h) _ hsp hw hW (by rw [hfr]; decide +kernel) (by rw [hfr]; exact hk) (fun _ h ↦ h), fun i hi ↦ ?_, R.align, r12, mm0⟩
  by_cases h1 : i = u
  · rw [h1, ite_eq_left (Nat.lt_succ_self u)]
    exact hnew
  have hold := R.cells i hi
  rw [show (if i < u + 1 then (openBasis a).a.getD i 0 else 0) = if i < u then (openBasis a).a.getD i 0 else 0 from if_congr (by omega) rfl rfl]
  refine eAt_keep (fun t ht ↦ ?_) hold
  have hin : InRange tp (24 * cellCount a) (off tp (24 * i) + BitVec.ofNat 64 t) := by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  refine k3 _ (R.built.mid.kept.own_stk E.home hto hin) fun p hp _ b' n hb' hx ↦ ?_
  obtain rfl := List.mem_singleton.mp hp
  rw [hr] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  exact Claims.elem_off (p := tp) (s := 24) (n := cellCount a) (by omega) hi hu h1 ht hx

/-- Element `x` of a buffer, as the aliases have it. -/
theorem elem_eval (env : Sym.Env) (p x : Sym) {n : Nat} (h : x.eval env = BitVec.ofNat 64 n) : (elemOf p x).eval env = off (p.eval env) (24 * n) := by
  show BinOp.add.apply .W64 _ (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (x.eval env) (BinOp.mul.apply .W64 (x.eval env) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [h]
  exact Claims.three_eight _ n

/-- The index of a lanes' factor. -/
theorem lane_index (l c : Nat) : BinOp.add.apply .W64 (BitVec.ofNat 64 l) (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 6)) = BitVec.ofNat 64 (64 * c + l) := by
  rw [shl_lit _ (by decide), addW, ← BitVec.ofNat_add]
  exact congrArg _ (by omega)

theorem zeros_mm (hl : lf.Holds (A.envAt k g m) k st) (h : lf.S.vreg .mm0 = some [.lit 0, .lit 0]) : Target.Lanes st.data .mm0 0 0 := ⟨_, .lit 0, .lit 0, hl.1.vregs .mm0 _ h, rfl, rfl⟩

/-- The place of row `l` in the table. -/
theorem row_place (hl : l < 64) : rowLen a * l + rowLen a ≤ cellCount a := by
  unfold cellCount
  rw [← Nat.mul_succ, Nat.mul_comm 64]
  exact Nat.mul_le_mul_left _ hl

/-! ## The claims -/

/-- **One claim's element**, from directive 3664. -/
theorem claim_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hl : l < 64) (hc : c < a.rest.length) (h : InRow' l (rowLen a * l + c) st.data) (hax : reg st.data .rax = BitVec.ofNat 64 (24 * c))
    (hcx : reg st.data .rcx = BitVec.ofNat 64 c) (h8 : reg st.data .r8 = BitVec.ofNat 64 (24 * a.rest.length)) (hpc : st.pc = Host.addrOf (k + 3664)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ InRow' l (rowLen a * l + (c + 1)) z.data ∧ ((c + 1 = a.rest.length ∧ z.pc = Host.addrOf (k + 3680)) ∨ (c + 1 < a.rest.length ∧ z.pc = Host.addrOf (k + 3664) ∧
      reg z.data .rax = BitVec.ofNat 64 (24 * (c + 1)) ∧ reg z.data .rcx = BitVec.ofNat 64 (c + 1) ∧ reg z.data .r8 = BitVec.ofNat 64 (24 * a.rest.length)))) st := by
  have hm : maxStackedClaims = 512 := rfl
  have b1 := (Blocks.stack_facts E.pre).1
  have hsz := lanes_size b1
  have hrl : rowLen a = a.rest.length + 192 := rfl
  have hcc : cellCount a = 64 * rowLen a := rfl
  have hpl := row_place (a := a) hl
  have R := h.rows
  have B := R.built
  have hi : 64 * c + l < (openLanes a).size := by rw [hsz]; omega
  obtain ⟨L1, L2, b, hb, hbx, hbr, -⟩ := lane_word E B (B.word (o := 11872) (v := lp.toNat) List.mem_cons_self) hi
  obtain ⟨C1, hto, C2⟩ := cell_seen E R (u := rowLen a * l + c) (by omega)
  have hval := table_claim b1 hl hc
  have hrow := h.r14
  generalize hw : (openLanes a).getD (64 * c + l) 0 = w at L2 hval
  generalize hd : rowLen a * l = d at *
  let g := ghosts m0 openFrame [off lp (24 * (64 * c + l)), off tp (24 * (d + c)), BitVec.ofNat 64 (24 * c), BitVec.ofNat 64 c, BitVec.ofNat 64 (24 * a.rest.length), BitVec.ofNat 64 (openLanes a).size, lp, BitVec.ofNat 64 l, off tp (24 * d), lw0 w, lw1 w, lw2 w]
  have hrs : pB.regions g = frameReg m0 openFrame 16 :: [(off lp (24 * (64 * c + l)), 24), (off tp (24 * (d + c)), 24)] := rfl
  have hst : ∀ z cs stp, (⟨cs, tB.S1, stp⟩ : Leaf).Holds (pB.envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(tp, 24 * cellCount a)] pB g ⟨cs, tB.S1, stp⟩ st.data z.data → InRow' l (d + (c + 1)) z.data := fun z cs stp hl hK ↦ by
    have k0 := go_word' hl (r := 2) (o := 0) rfl (.var 27) (by dsimp only; decide +kernel) (x := lw0 w) rfl
    have k1 := go_word' hl (r := 2) (o := 8) rfl (.var 28) (by dsimp only; decide +kernel) (x := lw1 w) rfl
    have k2 := go_word' hl (r := 2) (o := 16) rfl (.var 29) (by dsimp only; decide +kernel) (x := lw2 w) rfl
    have hnew : EAt z.data.dmem (off tp (24 * (d + c))) w := ProverAsm.Whir.X64.FoldRows.eAt_of_limbs fun j ↦ by
      match j with
      | 0 => exact usizeAt_of_wordAt k0 (BitVec.isLt _)
      | 1 => exact usizeAt_of_wordAt k1 (BitVec.isLt _)
      | 2 => exact usizeAt_of_wordAt k2 (BitVec.isLt _)
    have R2 := R.put E (by omega) hK 2 (by decide) rfl (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) rfl (hval ▸ hnew) (go_reg hl .r12 (.reg .r12) (by dsimp only; decide +kernel) R.r12) (zeros_mm hl (by dsimp only; decide +kernel))
    exact ⟨R2, go_reg hl .rbx (.reg .rbx) (by dsimp only; decide +kernel) h.rbx, go_reg hl .r9 (.var 23) (by dsimp only; decide +kernel) rfl, go_reg hl .r10 (.var 24) (by dsimp only; decide +kernel) rfl, go_reg hl .r11 (.var 25) (by dsimp only; decide +kernel) rfl,
      go_reg hl .r14 (.var 26) (by dsimp only; decide +kernel) (by rw [hd]; rfl), go_reg hl .r15 (.reg .r15) (by dsimp only; decide +kernel) h.r15⟩
  have t1 : (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 l) (BinOp.shl.apply .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 (openLanes a).size)) = false := by
    rw [lane_index, ultN (by omega) (by omega), decide_eq_true hi]; rfl
  have e24 : BinOp.add.apply .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * c)) = BitVec.ofNat 64 (24 * (c + 1)) := by rw [addW, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
  have t2 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (24 * a.rest.length)) (BinOp.add.apply .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * c)))) = !decide (c + 1 = a.rest.length) := by
    rw [e24, eqN (by omega) (by omega)]
    exact congrArg _ (decide_eq_decide.mpr (by omega))
  obtain ⟨env0, x0, y0, u0, u0a, u0b⟩ := R.mm0
  refine built_go E B [(tp, 24 * cellCount a)] (fun b hb ↦ List.mem_singleton.mp hb ▸ hto) tB hrs ⟨L1, C1, trivial⟩ (List.pairwise_pair.mpr (C2 b hb hbx _ _ (Nat.zero_lt_succ 23) L1.noWrap hbr)) hpc rfl
    ⟨hax, hcx, h8, h.r9, h.r10, h.r11, hrow, trivial⟩ ⟨word_in (n := 16) (B.word (o := 192) (v := 6) (List.mem_of_getElem? (i := 12) rfl)) rfl, L2 0, L2 1, L2 2, trivial⟩ trivial
    ⟨(elem_eval (pB.envAt k g st.data) (.var 24) (.bin .add .W64 (.var 25) (.bin .shl .W64 (.var 21) (.lit 6))) (lane_index l c)).trans (int0 _).symm, ?_, trivial⟩ ⟨Target.vec_two u0 u0a.symm u0b.symm, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial⟩ hr
    ⟨fun z hl _ _ ↦ absurd (t1.symm.trans hl.2.1.1) (by decide), fun z hl hz hK ↦ .done _ ⟨hz, hst z _ _ hl hK, .inr ⟨?_, hl.2.2, go_reg hl .rax (.bin .add .W64 (.lit 24) (.var 20)) (by dsimp only; decide +kernel) e24,
      go_reg hl .rcx (.bin .add .W64 (.var 21) (.lit 1)) (by dsimp only; decide +kernel) ((addW _ _).trans (BitVec.ofNat_add _ _).symm), go_reg hl .r8 (.var 22) (by dsimp only; decide +kernel) rfl⟩⟩,
      fun z hl hz hK ↦ .done _ ⟨hz, hst z _ _ hl hK, .inl ⟨?_, hl.2.2⟩⟩, trivial⟩
  · show BinOp.add.apply .W64 (off tp (24 * d)) (BitVec.ofNat 64 (24 * c)) = off tp (24 * (d + c)) + BitVec.ofInt 64 0
    rw [int0, addW, Nat.mul_add, ← off_off]
  · have := t2.symm.trans hl.2.1.1
    have := of_decide_eq_false ((Bool.not_eq_true' _).mp this)
    omega
  · have := t2.symm.trans hl.2.1.1
    exact of_decide_eq_true (by simpa using this)

/-- **The claims' elements of row `l`**, from directive 3658 to 3680. -/
theorem claims_row (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hl : l < 64) (h : InRow' l (rowLen a * l) st.data) (hax : reg st.data .rax = BitVec.ofNat 64 a.rest.length) (h8 : reg st.data .r8 = BitVec.ofNat 64 (24 * a.rest.length))
    (hpc : st.pc = Host.addrOf (k + 3658)) (hr : Reaches s0 st) : Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3680) ∧ InRow' l (rowLen a * l + a.rest.length) z.data) st := by
  have hm : maxStackedClaims = 512 := rfl
  have R := h.rows
  have loop : ∀ n c, a.rest.length - c = n → c < a.rest.length → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 3664) → InRow' l (rowLen a * l + c) y.data → reg y.data .rax = BitVec.ofNat 64 (24 * c) → reg y.data .rcx = BitVec.ofNat 64 c →
      reg y.data .r8 = BitVec.ofNat 64 (24 * a.rest.length) → Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3680) ∧ InRow' l (rowLen a * l + a.rest.length) z.data) y := fun n ↦ by
    induction n with
    | zero => exact fun c h1 h2 ↦ absurd h1 (by omega)
    | succ n ih =>
      intro c h1 h2 y hy hpy h hax hcx h8
      refine (claim_step E hn hl h2 h hax hcx h8 hpy hy).bind fun z ⟨hz, h', hx⟩ ↦ ?_
      rcases hx with ⟨he, hpz⟩ | ⟨hlt, hpz, r1, r2, r3⟩
      · exact .done _ ⟨hz, hpz, he ▸ h'⟩
      · exact ih (c + 1) (by omega) hlt z hz hpz h' r1 r2 r3
  let g := ghosts m0 openFrame [BitVec.ofNat 64 a.rest.length]
  have hrs : pA.regions g = frameReg m0 openFrame 16 :: [] := rfl
  obtain ⟨env0, x0, y0, u0, u0a, u0b⟩ := R.mm0
  have t1 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 a.rest.length)) (BitVec.ofNat 64 0) = decide (a.rest.length = 0) := by rw [andW, eqN (by omega) (by decide)]
  refine built_go E R.built [] (fun _ hb ↦ (nomatch hb)) tA hrs trivial .nil hpc rfl ⟨hax, trivial⟩ trivial trivial trivial ⟨Target.vec_two u0 u0a.symm u0b.symm, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ .done _ ⟨hz, hl.2.2, ?_⟩, fun z hl hz hK ↦ ?_, trivial⟩
  · rw [of_decide_eq_true (t1.symm.trans hl.2.1.1), Nat.add_zero]
    exact ⟨R.stay hK [] (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl (fun _ h ↦ h) (go_reg hl .r12 (.reg .r12) (by decide +kernel) R.r12) (zeros_mm hl (by decide +kernel)), go_reg hl .rbx (.reg .rbx) (by decide +kernel) h.rbx,
      go_reg hl .r9 (.reg .r9) (by decide +kernel) h.r9, go_reg hl .r10 (.reg .r10) (by decide +kernel) h.r10, go_reg hl .r11 (.reg .r11) (by decide +kernel) h.r11, go_reg hl .r14 (.reg .r14) (by decide +kernel) h.r14, go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15⟩
  · have h0 : 0 < a.rest.length := Nat.pos_of_ne_zero (of_decide_eq_false (t1.symm.trans hl.2.1.1))
    exact loop _ 0 rfl h0 z hz hl.2.2
      ⟨R.stay hK [] (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl (fun _ h ↦ h) (go_reg hl .r12 (.reg .r12) (by decide +kernel) R.r12) (zeros_mm hl (by decide +kernel)), go_reg hl .rbx (.reg .rbx) (by decide +kernel) h.rbx,
        go_reg hl .r9 (.reg .r9) (by decide +kernel) h.r9, go_reg hl .r10 (.reg .r10) (by decide +kernel) h.r10, go_reg hl .r11 (.reg .r11) (by decide +kernel) h.r11, go_reg hl .r14 (.reg .r14) (by decide +kernel) h.r14, go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15⟩
      (go_reg hl .rax (.lit 0) (by decide +kernel) rfl) (go_reg hl .rcx (.lit 0) (by decide +kernel) rfl) (go_reg hl .r8 (.reg .r8) (by decide +kernel) h8)

end

#guard_axioms claim_step
#guard_axioms claims_row

end ProverAsm.Whir.Open.Table
