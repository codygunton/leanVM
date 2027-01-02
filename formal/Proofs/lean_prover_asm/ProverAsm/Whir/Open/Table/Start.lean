module

public import ProverAsm.Whir.Open.Table.Room
public import ProverAsm.Whir.Open.Target.Scale
import all ProverAsm.Whir.Open.Table.Walks
import ProverAsm.Bus.X64.Table.Jobs.Ctl
import ProverAsm.Whir.Open.Claims.NewPattern
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The rows of the basis's table start (x86-64)

`rows_start`: from directive 3507 (`AtZeros`) to 3658, the head of the rows' loop, at row 0 (`AtRow`). On the way the code divides the count of the elements by the row's length; the rest is 0.
-/

namespace ProverAsm.Whir.Open.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen ProverAsm.Whir.Open.RingTerms
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Whir.Open.Claims (go_reg go_word go_word' eqN ultN range_ex off_inj)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks openBasis openLanes

@[expose] public section

/-- The words of the rows' loop. `q`, `lp`: the buffers of the rings and of the lanes' factors. -/
def rowWords (a : OpenArgs) (tp q lp : BitVec 64) : List (Nat × Nat) :=
  [(64, q.toNat), (24, 1), (168, 24 * rowLen a), (152, 24 * a.rest.length), (56, lp.toNat), (32, (openLanes a).size), (96, rowLen a), (80, tp.toNat), (160, cellCount a), (48, cellCount a), (192, 6)]

/-- **The first `u` elements of the table are there**, the others are 0. -/
def Cells (a : OpenArgs) (tp : BitVec 64) (u : Nat) (d : DataMem) : Prop := ∀ i < cellCount a, EAt d (off tp (24 * i)) (if i < u then (openBasis a).a.getD i 0 else 0)

/-- **Directive 3658**: row `l` starts. -/
structure AtRow [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (tp q lp : BitVec 64) (l : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(tp, 24 * cellCount a)] (openBasis a).terms (openLanes a).toList (rowWords a tp q lp) m
  cells : Cells a tp (rowLen a * l) m.dmem
  align : tp.toNat % 8 = 0
  lanes : VecOfAt m.dmem (ofr m0 11864) lp 24 8 (EAt m.dmem) (openLanes a).toList
  rings : VecOfAt m.dmem (ofr m0 5320) q 120 8 (RingAt m.dmem) (openBasis a).terms.rings
  few : l < 64
  rax : reg m .rax = BitVec.ofNat 64 a.rest.length
  rbx : reg m .rbx = BitVec.ofNat 64 ((64 - l) * rowLen a)
  r8 : reg m .r8 = BitVec.ofNat 64 (24 * a.rest.length)
  r9 : reg m .r9 = BitVec.ofNat 64 (openLanes a).size
  r10 : reg m .r10 = lp
  r11 : reg m .r11 = BitVec.ofNat 64 l
  r12 : reg m .r12 = 1
  r14 : reg m .r14 = off tp (24 * (rowLen a * l))
  r15 : reg m .r15 = a.stackVec
  mm0 : Target.Lanes m .mm0 0 0

end

public section

theorem zero_bytes : (0 : E).toBytes = List.replicate 24 0 := by decide +kernel

/-- The bytes of a word that is 0. -/
theorem word_zero {d : DataMem} {p : BitVec 64} (h : WordAt d p 8 0) : ∀ i < 8, d.get? (p + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
  have h1 := (usizeAt_of_wordAt h (by decide)).2
  have h2 : LeanVM.Protocol.KeccakHash.wordBytes (0 : Nat).toUInt64 = List.replicate 8 0 := by decide +kernel
  rw [h2] at h1
  exact (h1 i (by rw [List.length_replicate]; exact hi)).trans (by rw [List.getElem_replicate])

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {tp : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

/-- **The same state with other registers.** -/
theorem _root_.ProverAsm.Whir.Open.Built.same_mem (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m) (hsp : rspOf m' = rspOf m) (hdf : m'.df = m.df) (hd : m'.dmem = m.dmem) :
    Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m' := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  refine B.quiet (L := []) (kept_same E.home (by omega) B.mid.kept hsp hdf fun _ ↦ by rw [hd]) ⟨fun _ _ _ ↦ by rw [hd], fun _ _ _ _ ↦ by rw [hd], fun _ _ ↦ by rw [hd]⟩ (by decide +kernel) (fun _ hb _ ↦ hb) (fun b hb ↦ B.mid.held b (List.mem_append_left _ hb))
    (List.nodup_append.mp B.busy_nodup).1 (fun _ hb ↦ .inl hb) fun w hw ↦ ?_
  have := B.mid.more w hw
  unfold OfrWord at this ⊢
  rwa [hd]

/-- **All of the table is 0, and the count is divided**, from directive 3507 to 3537. -/
theorem divided (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : AtZeros rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp st.data) (hpc : st.pc = Host.addrOf (k + 3507)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3537) ∧ Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(tp, 24 * cellCount a)] (openBasis a).terms (openLanes a).toList (zeroWords a tp) z.data ∧
      Cells a tp 0 z.data.dmem ∧ reg z.data .rdx = 0 ∧ reg z.data .rbx = BitVec.ofNat 64 (cellCount a) ∧ reg z.data .r9 = BitVec.ofNat 64 (rowLen a) ∧ reg z.data .r12 = 1 ∧ reg z.data .r14 = BitVec.ofNat 64 a.rest.length ∧ reg z.data .r15 = a.stackVec) st := by
  have hF : openFrame = 18056 := rfl
  have hm : maxStackedClaims = 512 := rfl
  have hS := E.stack
  have B := h.built
  have hcc : cellCount a = 64 * (a.rest.length + 192) := rfl
  have hrl : rowLen a = a.rest.length + 192 := rfl
  have hto : (tp, 24 * cellCount a) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hlt := own_live B.mid.kept hto
  simp only at hlt
  have hs := clr_own E (kept_clr E.home (by omega) B.mid.kept) hto (o := 24 * cellCount a - 24) (n := 24) (by simp only; omega) (by decide)
  let g := ghosts m0 openFrame [off tp (24 * cellCount a - 24), tp, BitVec.ofNat 64 (24 * cellCount a), BitVec.ofNat 64 a.rest.length, BitVec.ofNat 64 (cellCount a), BitVec.ofNat 64 (rowLen a)]
  have hrs : xC.regions g = frameReg m0 openFrame 16 :: [(off tp (24 * cellCount a - 24), 24)] := rfl
  have t1 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (rowLen a)) (BitVec.ofNat 64 (rowLen a))) (BitVec.ofNat 64 0) = false := by rw [andW, eqN (by omega) (by decide)]; exact decide_eq_false (by omega)
  have t2 : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BinOp.or.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := fun x y hx hy ↦ by
    have e1 : BinOp.or.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 x ||| BitVec.ofNat 64 y := by simp [BinOp.apply]
    rw [e1, shrW _ (by decide), eqW]
    refine decide_eq_true (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, natW (by omega), natW (by omega), Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.or_lt_two_pow hx hy)]
    rfl
  refine built_go E B [(tp, 24 * cellCount a)] (fun c hc ↦ List.mem_singleton.mp hc ▸ hto) qC hrs ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rbx, h.r12, h.r14, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 56) (v := 1) List.mem_cons_self) rfl, word_in (n := 16) (B.word (o := 48) (v := cellCount a) (List.mem_of_getElem? (i := 1) rfl)) (natW (by omega)), word_in (n := 16) (B.word (o := 96) (v := rowLen a) (List.mem_of_getElem? (i := 4) rfl)) (natW (by omega)), trivial⟩
    trivial ⟨?_, trivial⟩ trivial trivial ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd (t1.symm.trans hl.2.1.1) (by decide), fun z hl hz hK ↦ ?_, fun z hl _ _ ↦ absurd ((t2 _ _ (by omega) (by omega)).symm.trans hl.2.1.1) (by decide), trivial⟩
  · show BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551592) (BinOp.add.apply .W64 tp (BitVec.ofNat 64 (24 * cellCount a))) = off tp (24 * cellCount a - 24) + BitVec.ofInt 64 0
    rw [int0, addW, addW, show (18446744073709551592#64) = -(24#64) by decide, BitVec.add_comm, ← BitVec.sub_eq_add_neg, off, show BitVec.ofNat 64 (24 * cellCount a) = BitVec.ofNat 64 (24 * cellCount a - 24) + 24#64 by rw [← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)],
      ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have hW : WritesIn xC g [(tp, 24 * cellCount a)] [(1, 0, 24)] := fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    refine ⟨by decide, _, List.mem_cons_self, fun q' hq ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := range_ex hq
    show InRange tp (24 * cellCount a) (off tp (24 * cellCount a - 24) + BitVec.ofNat 64 t)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  obtain ⟨-, -, k3⟩ := hK (o := 8) (f' := openFrame) [(1, 0, 24)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) hW
  have B2 := B.leaf (more' := zeroWords a tp) hK (fun _ h ↦ h) [(1, 0, 24)] (by decide +kernel) (by decide +kernel) hW (by decide +kernel) rfl (fun _ h ↦ h)
  have w0 := word_zero (go_word' hl (r := 1) (o := 0) rfl (.lit 0) (by decide +kernel) (x := 0) rfl)
  have w1 := word_zero (go_word' hl (r := 1) (o := 8) rfl (.lit 0) (by decide +kernel) (x := 0) rfl)
  have w2 := word_zero (go_word' hl (r := 1) (o := 16) rfl (.lit 0) (by decide +kernel) (x := 0) rfl)
  have hz0 : ∀ i < 24 * cellCount a, z.data.dmem.get? (tp + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
    by_cases hi2 : i < 24 * cellCount a - 24
    · refine (k3 _ (B.mid.kept.own_stk E.home hto (inRange_lt' hi)) fun p hp _ b' n hb' hx ↦ ?_).trans (h.zeros i hi2)
      obtain rfl := List.mem_singleton.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      obtain ⟨u, hu, hy⟩ := range_ex hx
      have hy : tp + BitVec.ofNat 64 i = off tp (24 * cellCount a - 24) + BitVec.ofNat 64 u := hy
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at hy
      have := off_inj hy (by omega) (by omega)
      omega
    · obtain ⟨j, hj, rfl⟩ : ∃ j < 24, i = 24 * cellCount a - 24 + j := ⟨i - (24 * cellCount a - 24), by omega, by omega⟩
      have e : ∀ o u, o + u = j → off (off tp (24 * cellCount a - 24)) o + BitVec.ofNat 64 u = tp + BitVec.ofNat 64 (24 * cellCount a - 24 + j) := fun o u h ↦ by
        rw [off_off, off, BitVec.add_assoc, ← BitVec.ofNat_add, ← h, Nat.add_assoc]
      by_cases h1 : j < 8
      · exact (e 0 j (Nat.zero_add _)) ▸ w0 j h1
      · by_cases h2 : j < 16
        · exact (e 8 (j - 8) (by omega)) ▸ w1 (j - 8) (by omega)
        · exact (e 16 (j - 16) (by omega)) ▸ w2 (j - 16) (by omega)
  have hC : Cells a tp 0 z.data.dmem := fun i hi ↦ by
    rw [ite_eq_right (Nat.not_lt_zero i)]
    unfold EAt
    rw [zero_bytes]
    intro j hj
    rw [List.length_replicate] at hj
    rw [List.getElem_replicate, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hz0 _ (by omega)
  have rax := go_reg hl .rax (.un .trunc .W32 (.var 22)) (by decide +kernel) rfl
  have rdx := go_reg hl .rdx (.lit 0) (by decide +kernel) (x := 0) rfl
  have r9 := go_reg hl .r9 (.var 23) (by decide +kernel) (x := BitVec.ofNat 64 (rowLen a)) rfl
  have hr9 : (low .W32 (BitVec.ofNat 64 (rowLen a))).toNat = rowLen a := by
    show (BitVec.setWidth 32 _).toNat = _
    rw [BitVec.toNat_setWidth, natW (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrx : (low .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 (cellCount a)))).toNat = cellCount a := by
    show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (cellCount a))))).toNat = _
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hdir : [divDir .W32 .r9].IsInfixAt Host.prog (k + 3536) := placed_infix E.placed (i := 3536) (by decide +kernel)
  rcases z with ⟨zd, zpc⟩
  have hzpc : zpc = Host.addrOf (k + 3536) := hl.2.2
  subst hzpc
  refine (eventually_reaches (ProverAsm.Bus.X64.Table.Fold.div_m (Rd := fun _ ↦ False) (Wr := fun _ ↦ False) (.inl rfl) hdir (m := zd) (by rw [show zd.regs.get64 .rdx = 0 from rdx]; rfl)
    (fun h0 ↦ by rw [show zd.regs.get64 .r9 = _ from r9] at h0; have := congrArg BitVec.toNat h0; rw [hr9] at this; have h00 : (0 : BitVec 32).toNat = 0 := rfl; exact absurd (this.trans h00) (by omega))).step1).mono fun y ⟨⟨h1, _, h3, h4, h5, h6⟩, hy⟩ ↦ ?_
  have hmod : umodW .W32 (zd.regs.get64 .rax) (zd.regs.get64 .r9) = 0 := by
    rw [show zd.regs.get64 .rax = _ from rax, show zd.regs.get64 .r9 = _ from r9]
    show BitVec.ofNat 64 ((low .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 (cellCount a)))).toNat % (low .W32 (BitVec.ofNat 64 (rowLen a))).toNat) = 0
    rw [hrx, hr9, hcc, hrl, Nat.mul_mod_left]
    rfl
  exact ⟨hz.trans hy, h1, B2.same_mem E (h4 .rsp (by decide) (by decide)) h6 h5, h5 ▸ hC, h3.trans hmod, (h4 .rbx (by decide) (by decide)).trans (go_reg hl .rbx (.var 22) (by decide +kernel) rfl), (h4 .r9 (by decide) (by decide)).trans r9,
    (h4 .r12 (by decide) (by decide)).trans (go_reg hl .r12 (.lit 1) (by decide +kernel) rfl), (h4 .r14 (by decide) (by decide)).trans (go_reg hl .r14 (.var 21) (by decide +kernel) rfl), (h4 .r15 (by decide) (by decide)).trans (go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15)⟩

/-- **The first row**, from directive 3507 to 3658. -/
theorem rows_start (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : AtZeros rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp st.data) (hpc : st.pc = Host.addrOf (k + 3507)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3658) ∧ ∃ q lp, AtRow rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp q lp 0 z.data) st := by
  refine (divided E hn h hpc hr).bind fun y ⟨hy, hpy, B, hC, rdx, rbx, r9, r12, r14, r15⟩ ↦ ?_
  have hF : openFrame = 18056 := rfl
  have hm : maxStackedClaims = 512 := rfl
  have hS := E.stack
  have b1 := (Blocks.stack_facts E.pre).1
  have hcc : cellCount a = 64 * (a.rest.length + 192) := rfl
  have hrl : rowLen a = a.rest.length + 192 := rfl
  have hto : (tp, 24 * cellCount a) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hr1 : (openBasis a).terms.rings.length = 1 := by rw [← ringed_all b1]; rfl
  obtain ⟨lp, hv⟩ := id B.lanes
  obtain ⟨q, hq⟩ := id B.terms.2.2.2.1
  rw [ofr_off] at hq
  have v1 := hv.2.1
  have v2 := hv.2.2.1
  have q1 := hq.2.1
  have q2 := hq.2.2.1
  rw [ofr_off] at v1 v2 q1 q2
  rw [Array.length_toList] at v2
  rw [hr1] at q2
  have hv2 := v2.1
  let g := ghosts m0 openFrame [BitVec.ofNat 64 (cellCount a), BitVec.ofNat 64 (rowLen a), BitVec.ofNat 64 a.rest.length, BitVec.ofNat 64 a.rest.length, lp, BitVec.ofNat 64 (openLanes a).size, q, tp]
  have hrs : xD.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have t1 : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 (rowLen a)) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 (rowLen a))) = false := by
    rw [ultN (by omega) (by omega), decide_eq_true (by omega)]; rfl
  have t2 : (CmpOp.ult.apply .W64 (BitVec.ofNat 64 (rowLen a)) (BitVec.ofNat 64 (cellCount a)) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 (rowLen a)) (BitVec.ofNat 64 (cellCount a))) = true := by
    rw [ultN (by omega) (by omega), decide_eq_true (by omega), Bool.true_or]
  have e24 : BinOp.add.apply .W64 (BitVec.ofNat 64 4608) (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 a.rest.length) (BinOp.mul.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = BitVec.ofNat 64 (24 * rowLen a) := by
    rw [addW, addW, mulW, mulW, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) qD hrs trivial .nil hpy rfl ⟨rdx, rbx, r9, r12, r14, trivial⟩
    ⟨word_in (n := 16) (B.late (o := 18064) (v := a.rest.length) (by simp [openLate])) (natW (by omega)), word_in (n := 16) (o := 11872) (wordAt_of_usizeAt v1) rfl, word_in (n := 16) (o := 11880) (wordAt_of_usizeAt v2) (natW hv2), word_in (n := 16) (o := 5328) (wordAt_of_usizeAt q1) rfl,
      word_in (n := 16) (o := 5336) (wordAt_of_usizeAt q2) rfl, word_in (n := 16) (B.late (o := 216) (v := 1) (by simp [openLate])) rfl, word_in (n := 16) (B.word (o := 80) (v := tp.toNat) (List.mem_of_getElem? (i := 3) rfl)) rfl, trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial⟩ hy ⟨fun z hl _ _ ↦ absurd (t1.symm.trans hl.2.1.1) (by decide), fun z hl hz hK ↦ ?_, fun z hl _ _ ↦ absurd (t2.symm.trans hl.2.1.1) (by decide), trivial⟩
  have hsub : ∀ w ∈ [(96, rowLen a), (80, tp.toNat), (160, cellCount a), (48, cellCount a), (192, 6)], w ∈ [(48, cellCount a), (160, cellCount a), (80, tp.toNat), (96, rowLen a), (192, 6)] := (List.perm_iff_count.mpr fun c ↦ by
    simp only [List.count_cons, List.count_nil]
    omega : List.Perm _ _).subset
  have hlim : writesWithin qD.S1 [(0, 32, 48), (0, 64, 80), (0, 160, 168), (0, 176, 192)] = true := by decide +kernel
  obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [(0, 32, 48), (0, 64, 80), (0, 160, 168), (0, 176, 192)] (by decide +kernel) (Nat.add_comm _ _) hlim (frame_writes (by decide +kernel))
  have B2 := B.leaf (more' := [(96, rowLen a), (80, tp.toNat), (160, cellCount a), (48, cellCount a), (192, 6)]) hK (fun _ hb ↦ (nomatch hb)) [(0, 32, 48), (0, 64, 80), (0, 160, 168), (0, 176, 192)] (by decide +kernel) hlim (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun w hw ↦ List.mem_cons_of_mem _ (hsub w hw))
  have B3 : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(tp, 24 * cellCount a)] (openBasis a).terms (openLanes a).toList (rowWords a tp q lp) z.data := ((((((B2.add (go_word hrs hl 32 (.var 23) (by decide +kernel) (natW hv2))).add (go_word hrs hl 56 (.var 22) (by decide +kernel) rfl)).add
    (go_word hrs hl 152 (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 2))) (by decide +kernel) ((congrArg BitVec.toNat (times_24 _)).trans (natW (by omega))))).add
    (go_word hrs hl 168 (.bin .add .W64 (.lit 4608) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8))) (by decide +kernel) ((congrArg BitVec.toNat e24).trans (natW (by omega))))).add (go_word hrs hl 24 (.lit 1) (by decide +kernel) rfl)).add
    (go_word hrs hl 64 (.var 24) (by decide +kernel) rfl))
  have ho : OwnSame own y.data.dmem z.data.dmem := k2.held.sub fun c hc ↦ List.mem_filter.mpr ⟨hc, rfl⟩
  obtain ⟨lp', hv'⟩ := id B3.lanes
  have el : lp' = lp := BitVec.eq_of_toNat_eq (by
    have h1 := (wordAt_of_usizeAt hv'.2.1).2
    have h2 := (Same.word k2 (o := 11872) (by decide +kernel) (by decide) (wordAt_of_usizeAt v1)).2
    rw [ofr_off] at h1
    exact h1.symm.trans h2)
  obtain ⟨q', hq'⟩ := id B3.terms.2.2.2.1
  rw [ofr_off] at hq'
  have eq : q' = q := BitVec.eq_of_toNat_eq (by
    have h1 := (wordAt_of_usizeAt hq'.2.1).2
    have h2 := (Same.word k2 (o := 5328) (by decide +kernel) (by decide) (wordAt_of_usizeAt q1)).2
    rw [ofr_off] at h1
    exact h1.symm.trans h2)
  refine .done _ ⟨hz, hl.2.2, q, lp, B3, fun i hi ↦ ?_, ?_, el ▸ hv', eq ▸ hq', by decide, go_reg hl .rax (.var 21) (by decide +kernel) rfl, go_reg hl .rbx (.var 18) (by decide +kernel) rfl, go_reg hl .r8 (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 21) (.lit 8)) (.lit 2))) (by decide +kernel) (times_24 _),
    go_reg hl .r9 (.var 23) (by decide +kernel) rfl, go_reg hl .r10 (.var 22) (by decide +kernel) rfl, go_reg hl .r11 (.lit 0) (by decide +kernel) rfl, go_reg hl .r12 (.lit 1) (by decide +kernel) rfl, go_reg hl .r14 (.var 25) (by decide +kernel) (by rw [Nat.mul_zero, Nat.mul_zero, off_zero]; rfl), go_reg hl .r15 (.reg .r15) (by decide +kernel) r15,
    ⟨_, .lit 0, .lit 0, hl.1.vregs .mm0 [.lit 0, .lit 0] (by decide +kernel), rfl, rfl⟩⟩
  · rw [Nat.mul_zero]
    refine eAt_keep (fun u hu ↦ ?_) (hC i hi)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ho _ hto _ (inRange_lt' (by simp only; omega))
  · exact h.align

end

#guard_axioms rows_start

end ProverAsm.Whir.Open.Table
