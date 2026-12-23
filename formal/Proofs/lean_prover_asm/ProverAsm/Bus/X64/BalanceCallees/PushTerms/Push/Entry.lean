module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Acc
public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Walks
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Proof

/-!
# `leaf::push_terms`: the entry

The entry cut from `PushTermsPre` (`entry_at`): the frame, `w`, the constant, the coordinate's tag word, the jump
table and the nibble table. The walk's one leaf is the jump through the table (the cut knows none of its words), whose target
`JumpTableAt` resolves to the arm of the coordinate's tag (`jump_target`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Commit.X64 (toNat_sub_ofNat Apart.symm wfro_of)
open ProverX64V3Clmul.Bus.LeafPushTerms (jumpTargets)
open ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm (ww_of_edge ww_of_exit ww_of_call)
open ProverAsm.Bus.X64.Coarsen (df_leaf)


set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- `push_terms`' code. -/
abbrev pcode : List Directive := ProverX64V3Clmul.Bus.LeafPushTerms.code

/-- The entry's label regions. -/
def labs : List (Label × Nat) := [(jtL, 28), (nibL, 16)]

/-- A coordinate's tag. -/
def tagOf : Coord → Nat
  | .const _ => 0
  | .col _ => 1
  | .scaled _ _ => 2
  | .prod _ _ _ => 3
  | .index => 4
  | .publicCol _ => 5
  | .sum _ => 6

theorem tagOf_lt (c : Coord) : tagOf c < 7 := by cases c <;> simp [tagOf]

/-- The tag word. -/
theorem coord_tag {d : DataMem} {a : BitVec 64} {c : Coord} (h : TCoordAt d a c) : UsizeAt d a (tagOf c) := by
  cases c with
  | const _ => exact h.1
  | col _ => exact h.1
  | scaled _ _ => exact h.1
  | prod _ _ _ => exact h.1
  | index => exact h
  | publicCol _ => exact h.1
  | sum _ => exact h.1

theorem csize_ge (c : Coord) : 8 ≤ csize c := by cases c <;> simp [csize]

theorem csize_le (c : Coord) : csize c ≤ 32 := by cases c <;> simp [csize]

/-- The arms' directives, by tag. -/
def armI : List Nat := [17, 127, 55, 91, 52, 132, 154]

theorem arm_labels : ∀ j (h : j < 7), pcode[armI[j]!]? = some (Kraken.Directive.label (pushTermsArms[j]'(by simp [pushTermsArms]; omega))) := by
  decide +kernel

/-- The arm of a coordinate, by its tag. -/
def armOf (c : Coord) : Cut2 := arm (armI[tagOf c]!) (csize c)

theorem armOf_i (c : Coord) : (armOf c).i = armI[tagOf c]! := rfl

/-- The jump's target. -/
def jtT : Sym :=
  .bin .add .W64 (.label ".LJTI383_0") (.un (.sext .W32) .W64 (.loadx 4 0 (.bin .mul .W64 (.load 3 0 8) (.lit 4)) 4))

section
variable [Host] {k : Nat} {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 112 labs

theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 112, 120), (reg m0 .rsi, 24), (reg m0 .r8, 24), (reg m0 .rdi, 8), (jtA, 28),
        (nibA, 16)] := by
  show [(g0 m0 17, 120), (g0 m0 4, 24), (g0 m0 8, 24), (g0 m0 5, 8), (g0 m0 18, 28), (g0 m0 19, 16)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 112 := by rw [g0, entryG_low (by decide)]; rfl
  have hr : ∀ r : Reg64, r.idx < 18 → g0 m0 r.idx = reg m0 r := fun r h => by
    rw [g0, entryG_low h]; exact fixedG_reg m0 112 r
  have h18 : g0 m0 18 = jtA := by unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs]⟩]; rfl
  have h19 : g0 m0 19 = nibA := by unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs]⟩]; rfl
  have h4 : g0 m0 4 = reg m0 .rsi := hr .rsi (by decide)
  have h8 : g0 m0 8 = reg m0 .r8 := hr .r8 (by decide)
  have h5 : g0 m0 5 = reg m0 .rdi := hr .rdi (by decide)
  rw [h17, h18, h19, h4, h8, h5]

namespace Facts
variable (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-- A region off the stack is apart from the frame. -/
theorem apart_frame (hS : 112 ≤ SS) {b : BitVec 64} {n : Nat} (ho : OffStack m0 SS b n) :
    Apart (rspOf m0 - BitVec.ofNat 64 112) 120 b n := by
  obtain ⟨hS0, hS1⟩ := h.stack
  obtain ⟨hnw, hap⟩ := ho
  unfold Apart at hap ⊢
  rw [toNat_sub_ofNat hS0] at hap
  rw [toNat_sub_ofNat (by omega)]
  omega

/-- Bytes the function only reads are off the stack. -/
theorem mine_offStack {b : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap b n)
    (hm : ∀ i < n, MineF σ0 SS m0 (Xv m0 tp cap) (b + BitVec.ofNat 64 i)) : OffStack m0 SS b n := by
  obtain ⟨hS0, hS1⟩ := h.stack
  refine ⟨hnw, ?_⟩
  have := ProverAsm.Commit.X64.Standard.apart_of_not_inRange (a := rspOf m0 - BitVec.ofNat 64 SS) (n := SS + 8)
    (by rw [toNat_sub_ofNat hS0]; omega) hnw (by omega) (by omega) fun i hi hin => (hm i hi).2.2.1 hin
  exact this.symm

/-- The coordinate's first `n` bytes, off the stack. -/
theorem coord_off {n : Nat} (hn : n ≤ csize c) (hn0 : 0 < n) : OffStack m0 SS (reg m0 .rdi) n :=
  h.mine_offStack hn0 (by have := h.cnw; have := csize_le c; unfold NoWrap at *; omega)
    fun i hi => h.mine_coord (by omega)

/-- The constant is apart from the coordinate's bytes. -/
theorem k_coord {n : Nat} (hn : n ≤ csize c) (hn0 : 0 < n) : Apart (reg m0 .r8) 24 (reg m0 .rdi) n := by
  obtain ⟨-, -, ⟨⟨hnK, -⟩, -⟩, -⟩ := h.reg_parts
  exact ProverAsm.Commit.X64.Standard.apart_of_not_inRange hnK (h.coord_off hn hn0).1 (by omega) hn0
    fun i hi => h.coord_not_k (by omega)

/-- The coordinate's bytes are none of the `Vec`'s or the buffer's. -/
theorem coord_src {i : Nat} (hi : i < csize c) : ¬Src σ0 m0 tp cap (reg m0 .rdi + BitVec.ofNat 64 i) := fun hs =>
  Facts.src_not_mine hs (h.mine_coord hi)

end Facts

/-! ## The entry cut -/

theorem and15_toNat (x : BitVec 64) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

theorem tab0_byte : ∀ i (h : i < 8),
    Statement.Bus.reduceNibbles[i]'(by simp [Statement.Bus.reduceNibbles]; omega) = Sym.byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) i := by
  decide

theorem tab1_byte : ∀ i (h : i < 8),
    Statement.Bus.reduceNibbles[8 + i]'(by simp [Statement.Bus.reduceNibbles]; omega) =
      Sym.byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1) i := by
  decide

namespace Facts
variable (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hS : 112 ≤ SS) : (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := h.stack
  obtain ⟨⟨hoV, -⟩, ⟨hoW, -⟩, ⟨hoK, -⟩, -, ⟨hoN, -⟩, ⟨hoJ, -⟩, -, -, -, -, -, hWK, -, -, hKN, hKJ, -⟩ := h.reg_parts
  have hoC := h.coord_off (n := 8) (csize_ge c) (by decide)
  have hKC := h.k_coord (n := 8) (csize_ge c) (by decide)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 112) 120 := by unfold NoWrap; rw [toNat_sub_ofNat (by omega)]; omega
  have hFW := h.apart_frame hS hoW
  have hFK := h.apart_frame hS hoK
  have hFC := h.apart_frame hS hoC
  have hFN := h.apart_frame hS hoN
  have hFJ := h.apart_frame hS hoJ
  have hmF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 112) 120 := fun i hi =>
    (frame_ok h.rt hS h.x_off (by rw [frame_byte h.rt hS hi]; omega) (by rw [frame_byte h.rt hS hi]; omega)).1
  have hmC : Mapped m0.dmem (reg m0 .rdi) 8 := fun i hi => TCoordAt.mapped h.coord i (by have := csize_ge c; omega)
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hoW.1
    | 2, hb => cases hb; exact hoK.1
    | 3, hb => cases hb; exact hoC.1
    | 4, hb => cases hb; exact hoJ.1
    | 5, hb => cases hb; exact hoN.1
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmF
    | 1, hb => cases hb; exact h.mapped_w
    | 2, hb => cases hb; exact h.mapped_k
    | 3, hb => cases hb; exact hmC
    | 4, hb => cases hb; exact h.mapped_jt
    | 5, hb => cases hb; exact h.mapped_nib
  · have hro' : r ∉ [1, 3, 4, 5] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hFW hFK hFC hFN hFJ hWK hKN hKJ hKC
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; exact hFW
    | 0, 2, hb, hb' => cases hb; cases hb'; exact hFK
    | 0, 3, hb, hb' => cases hb; cases hb'; exact hFC
    | 0, 4, hb, hb' => cases hb; cases hb'; exact hFJ
    | 0, 5, hb, hb' => cases hb; cases hb'; exact hFN
    | 2, 0, hb, hb' => cases hb; cases hb'; omega
    | 2, 1, hb, hb' => cases hb; cases hb'; omega
    | 2, 3, hb, hb' => cases hb; cases hb'; exact hKC
    | 2, 4, hb, hb' => cases hb; cases hb'; exact hKJ
    | 2, 5, hb, hb' => cases hb; cases hb'; exact hKN
    | 0, 0, _, _ => exact absurd rfl hne
    | 2, 2, _, _ => exact absurd rfl hne
    | 1, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'
    | 4, _, _, _ => simp at hro'
    | 5, _, _, _ => simp at hro'

/-- **At the entry.** -/
theorem entry_at (hS : 112 ≤ SS) :
    AtP k m0 σ0 SS tp cap entry (fun _ d => d = m0) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hb : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) → ∀ i < n,
      ¬OutF σ0 SS 112 m0 (Xv m0 tp cap) (b + BitVec.ofNat 64 i) := by
    obtain ⟨-, -, ⟨hoK, hnK⟩, -, -, -, -, hVK, -, -, -, -, -, hKT, -⟩ := h.reg_parts
    obtain ⟨hS0, hS1⟩ := h.stack
    intro r b n hr i hi
    rw [entry_regions] at hr
    match r, hr with
    | 0, hr =>
      cases hr
      exact (frame_ok h.rt hS h.x_off (by rw [frame_byte h.rt hS hi]; omega) (by rw [frame_byte h.rt hS hi]; omega)).2.2
    | 1, hr => cases hr; exact (h.mine_w hi).not_out h.rt
    | 2, hr =>
      cases hr
      rintro (ho | hs | hx)
      · exact hnK i hi ho
      · obtain ⟨hnw, hap⟩ := hoK
        unfold Apart at hap; unfold NoWrap at hnw
        rw [toNat_sub_ofNat hS0] at hap
        rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)] at hs
        omega
      · obtain ⟨⟨⟨hnV, -⟩, -⟩, -, -, ⟨⟨hnT, -⟩, -⟩, -⟩ := h.reg_parts
        rcases hx with hx | hx
        · exact Apart.not_inRange hVK.symm hoK.1 hnV hi hx
        · exact Apart.not_inRange hKT hoK.1 hnT hi hx
    | 3, hr => cases hr; exact (h.mine_coord (by have := csize_ge c; omega)).not_out h.rt
    | 4, hr => cases hr; exact (h.mine_jt hi).not_out h.rt
    | 5, hr => cases hr; exact (h.mine_nib hi).not_out h.rt
  have hbase5 : (entry.envAt k (g0 m0) m0).base 5 = nibA := by
    rw [Env.base_eq (show (entry.envAt k (g0 m0) m0).regions[5]? = some (nibA, 16) by rw [entry_regions]; rfl)]
  refine At2.entry2b (fsz := 112) (rest := [(Reg64.rsi.idx, 24), (Reg64.r8.idx, 24), (Reg64.rdi.idx, 8)])
    (labs := labs) (lw := nibW 5) (ret := 0) (ro := [1, 3, 4, 5]) (bd := [(.load 3 0 8, 7), alignFact 5 16])
    (h.entry_wf hS) (fun wr hw i hi => ?_) hb (fun q hq => ?_) rfl
  · simp only [nibW, List.mem_cons, List.not_mem_nil, or_false] at hw
    have ht := h.tab.1
    rcases hw with rfl | rfl <;> simp only at hi
    · show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 5 + BitVec.ofNat 64 (0 + i)) = _
      rw [hbase5, Nat.zero_add]
      exact (ht i (by simp [pushTermsTable, Statement.Bus.reduceNibbles]; omega)).trans
        (congrArg some (tab0_byte i hi))
    · show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 5 + BitVec.ofNat 64 (8 + i)) = _
      rw [hbase5]
      exact (ht (8 + i) (by simp [pushTermsTable, Statement.Bus.reduceNibbles]; omega)).trans
        (congrArg some (tab1_byte i hi))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show ((entry.envAt k (g0 m0) m0).load 3 0 8).toNat < 7
      rw [ProverAsm.Bus.X64.Coarsen.load_usize (show (entry.envAt k (g0 m0) m0).regions[3]? = some (reg m0 .rdi, 8)
        by rw [entry_regions]; rfl) (show UsizeAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) (tagOf c) by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact coord_tag h.coord)]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tagOf c < 2 ^ 64 by have := tagOf_lt c; omega)]
      exact tagOf_lt c
    · show (BinOp.apply .and .W64 ((entry.envAt k (g0 m0) m0).base 5 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [and15_toNat, hbase5, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      have := h.tab.2
      simp only [pushTermsTable, Statement.tableAlign] at this
      simp at this
      have h16 : nibA.toNat % 16 = 0 := this
      omega

/-- **The jump's target** is the arm of the coordinate's tag. -/
theorem jump_target (hp : Placed pcode k) :
    Int64.ofBitVec (jtT.eval (entry.envAt k (g0 m0) m0)) = Host.addrOf (k + (armOf c).i) := by
  set E := entry.envAt k (g0 m0) m0
  have htag := tagOf_lt c
  have hb3 : E.regions[3]? = some (reg m0 .rdi, 8) := by rw [entry_regions]; rfl
  have hb4 : E.regions[4]? = some (jtA, 28) := by rw [entry_regions]; rfl
  have hl3 : E.load 3 0 8 = BitVec.ofNat 64 (tagOf c) :=
    ProverAsm.Bus.X64.Coarsen.load_usize hb3 (show UsizeAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) (tagOf c) by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact coord_tag h.coord)
  obtain ⟨v, hw, hv⟩ := h.jt (tagOf c) (by simp [pushTermsArms]; omega)
  have hidx : ((Sym.bin .mul .W64 (.load 3 0 8) (.lit 4)).eval E).toNat = 4 * tagOf c := by
    show (BinOp.apply .mul .W64 (E.load 3 0 8) (BitVec.ofNat 64 4)).toNat = _
    rw [hl3]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show tagOf c < 2 ^ 64 by omega)]
    omega
  have hload : (Sym.loadx 4 0 (.bin .mul .W64 (.load 3 0 8) (.lit 4)) 4).eval E = BitVec.ofNat 64 v.toNat := by
    show E.load 4 (0 + _) 4 = _
    rw [hidx, Nat.zero_add]
    exact load_of_wordAt (by rw [Env.base_eq hb4]; exact hw)
  show Int64.ofBitVec (BinOp.apply .add .W64 (Kraken.Labels.label! ".LJTI383_0").toBitVec
    (UnOp.apply (.sext .W32) .W64 _)) = _
  rw [hload]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  have hsx : ((BitVec.ofNat 64 v.toNat).setWidth 32).signExtend 64 = v.signExtend 64 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [BitVec.setWidth_eq, hsx]
  show Int64.ofBitVec (addrOf pushTermsJT + v.signExtend 64) = _
  rw [hv, hp.label (arm_labels (tagOf c) htag)]
  rfl

omit h in
theorem armOf_mem (c : Coord) : armOf c ∈ arms := by
  cases c
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

omit h in
theorem entry_edge (c : Coord) : edgeOk2 [] entry (armOf c) 4 wEntry.S0 frameLim = true := by
  cases c
  · exact entry_const
  · exact entry_col
  · exact entry_scaled
  · exact entry_prod
  · exact entry_index
  · exact entry_pub
  · exact entry_sum

omit h in
/-- A byte of the frame's ranges below the return address. -/
theorem frameLim_in {env : Env} (hb : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 112, 120))
    (hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 112) 120) {a : BitVec 64} (ha : InLim env frameLim a) :
    InRange (rspOf m0 - BitVec.ofNat 64 112) 120 a := by
  obtain ⟨q, hq, b, sz, hb', h1, h2⟩ := ha
  simp only [frameLim, List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [inRange_iff hnw]
  simp only at h1 h2
  omega

/-- **From the entry to the arm of the coordinate's tag**, the terms and the constant the entry's. -/
theorem entry_step (hp : Placed pcode k) (hS : 112 ≤ SS) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtP k m0 σ0 SS tp cap (armOf c)
      (fun _ d => Acc rt σ0 m0 tp cap (ts, kc) d) g' st') ⟨m0, Host.addrOf k⟩ := by
  have hA := h.entry_at (k := k) hS
  obtain ⟨hS0, hS1⟩ := h.stack
  obtain ⟨-, -, ⟨hoK, -⟩, -⟩ := h.reg_parts
  set E := entry.envAt k (g0 m0) m0 with hE
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hpc' : st'.pc = Host.addrOf (k + (armOf c).i) := hpc.trans (h.jump_target hp)
  have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hnwF : NoWrap (rspOf m0 - BitVec.ofNat 64 112) 120 := by
    unfold NoWrap; rw [toNat_sub_ofNat (by omega)]; omega
  have h0 : Same0 m0 st'.data := (hm.sameOutside_within hA.wf (ww_of_edge (entry_edge c))).mono fun a ha =>
    frameLim_in (by rw [entry_regions]; rfl) hnwF ha
  have hg5 : gOf [] E 5 = reg m0 .rdi := by
    show g0 m0 5 = _; rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 112 .rdi
  have hg19 : gOf [] E 19 = nibA := by
    show g0 m0 19 = _; unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs]⟩]; rfl
  have hcs := csize_le c
  have hcg := csize_ge c
  refine .done _ ⟨_, hA.next (B := armOf c) hm hpc' (entry_edge c) ?_ (fun q hq => by cases hq) ?_
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
      (List.all_eq_true.mp entry_cov _ (armOf_mem c)) h)) fun h => h.elim)
    (h.acc0 hS h0 hk ((df_leaf hm).trans h.df))⟩
  · intro r hr b n hb
    have hr4 : r = 4 := by
      rcases Nat.lt_or_ge r 5 with h5 | h5
      · omega
      · rw [Cut.regions_get, List.getElem?_eq_none (by simp [armOf, arm]; omega)] at hb; cases hb
    subst hr4
    have hb' : (armOf c).regions (gOf [] E) = [((gOf [] E) 17, 120), (gOf [] E 4, 24), (gOf [] E 8, 24),
        (gOf [] E 19, 16), (gOf [] E 5, csize c)] := rfl
    rw [hb', hg5] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨(TCoordAt.mapped h.coord).of_kept hk, by have := h.cnw; unfold NoWrap at *; omega,
      fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi => (h.mine_coord hi).not_out h.rt, fun hb => absurd hb (by
        simp [armOf, arm])⟩
    have hro2 : r2 ∉ [1, 3, 4] := by
      rcases hro with hro | hro
      · exact absurd (by simp : 4 ∈ [1, 3, 4]) hro
      · exact hro
    rw [hb'] at hb2
    match r2, hb2 with
    | 0, hb2 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      have : gOf [] E 17 = rspOf m0 - BitVec.ofNat 64 112 := by show g0 m0 17 = _; rw [g0, entryG_low (by decide)]; rfl
      rw [this]
      exact (h.apart_frame hS (h.coord_off le_rfl (by omega))).symm
    | 2, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      have : gOf [] E 8 = reg m0 .r8 := by
        show g0 m0 8 = _; rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 112 .r8
      rw [this]
      exact (h.k_coord le_rfl (by omega)).symm
    | 1, _ => simp at hro2
    | 3, _ => simp at hro2
    | 4, _ => exact absurd rfl hne
    | r2 + 5, hb2 => simp at hb2
  · intro q hq
    simp only [armOf, arm, alignFact, List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .and .W64 (((armOf c).envAt k (gOf [] E) st'.data).base 3 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15)).toNat < 1
    rw [and15_toNat, Env.base_eq (show ((armOf c).envAt k (gOf [] E) st'.data).regions[3]? = some (gOf [] E 19, 16)
      from rfl), hg19, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have := h.tab.2
    simp only [pushTermsTable, Statement.tableAlign] at this
    simp at this
    have h16 : nibA.toNat % 16 = 0 := this
    omega

end Facts

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
