module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Model
public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Cuts
public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Spec
public import ProverAsm.Commit.X64.Finish.Kit
public import ProverAsm.Commit.X64.Mem

/-!
# `leaf::push_terms`: the entry's facts and the state between calls

`PushTermsPre` unpacked (`Facts`); the function's outer memory is `Finish.OutF` with `X` the terms' `Vec` and their
buffer at the entry (`Xv`). The regions the cuts carry are bytes the function only reads (`MineF`): `w`, the
constant, the tables, the coordinate.

Between `add_term`'s and the recursive calls the terms and the constant are the model's so far (`Acc`): the
runtime at some `σ` (`RtIn`), the terms in a buffer whose bytes were the runtime's, unmapped or the entry's buffer
(`Src`), the entry's other live blocks kept, neither the `Vec` nor the constant the runtime's.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Commit.X64 (toNat_sub_ofNat Apart.symm)

set_option Elab.async false

@[expose] public section

/-- The stack `push_terms` has for `c`: `S` and `112` bytes a level. -/
abbrev stk (S : Nat) (c : Coord) : Nat := S + 112 * c.height

/-- The function's outer memory besides the runtime's and the stack: the terms' `Vec` and their buffer. -/
abbrev Xv (m0 : MachineData) (tp : BitVec 64) (cap : Nat) (a : BitVec 64) : Prop :=
  InRange (reg m0 .rcx) 24 a ∨ InRange tp (48 * cap) a

/-- At a cut of `push_terms`, entered from `m0`, with `SS` bytes of stack. -/
abbrev AtP [Host] (k : Nat) (m0 : MachineData) (σ0 : RtState) (SS : Nat) (tp : BitVec 64) (cap : Nat)
    (c : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtF k m0 112 σ0 SS (Xv m0 tp cap) c P g st

/-- The nibble table's and the jump table's addresses. -/
abbrev nibA [Kraken.Labels] : BitVec 64 := addrOf ".LCPI383_0"
abbrev jtA [Kraken.Labels] : BitVec 64 := addrOf ".LJTI383_0"

/-- **`PushTermsPre`, unpacked**, `SS` the stack. -/
structure Facts [Kraken.Labels] (rt : Runtime) (SS : Nat) (σ0 : RtState) (c : Coord) (w : E) (pub : Nat)
    (ts : Array Term) (kc : E) (tp : BitVec 64) (cap : Nat) (inputs : BitVec 64 → Prop) (m0 : MachineData) :
    Prop where
  df : m0.df = false
  rt : RtPre rt SS σ0 m0
  coord : TCoordAt m0.dmem (reg m0 .rdi) c
  cnw : NoWrap (reg m0 .rdi) 32
  cl : ∀ d, (∀ p, inputs p → d.get? p = m0.dmem.get? p) → TCoordAt d (reg m0 .rdi) c
  hw : BytesAt m0.dmem (reg m0 .rsi) w.toBytes
  hpub : (reg m0 .rdx).toNat = pub
  pubs : ∀ s ∈ c.publics, pub + s < 2 ^ 64
  terms : TermsAt m0.dmem (reg m0 .rcx) tp ts
  hcap : UsizeAt m0.dmem (reg m0 .rcx) cap
  live : cap = 0 ∨ (tp, 48 * cap) ∈ σ0.live
  hk : BytesAt m0.dmem (reg m0 .r8) kc.toBytes
  tab : Statement.TableDataAt m0.dmem pushTermsTable
  jt : JumpTableAt m0.dmem pushTermsJT pushTermsArms
  regs : Regions σ0 m0 SS ([(reg m0 .rcx, 24), (reg m0 .rsi, 24), (reg m0 .r8, 24), (tp, 48 * cap)] ++
    pushTermsRodata)
  inp : ∀ p, inputs p → ¬σ0.own p ∧ ¬scratchRet m0 SS p ∧ ¬InRange (reg m0 .rcx) 24 p ∧
    ¬InRange (reg m0 .r8) 24 p ∧ ¬InRange tp (48 * cap) p

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}

theorem Facts.of_pre (h : PushTermsPre rt S σ0 c w pub ts kc tp cap inputs m0) :
    Facts rt (stk S c) σ0 c w pub ts kc tp cap inputs m0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

end

namespace Facts
variable [Kraken.Labels] {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}
  (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-! ## The regions -/

/-- The six regions of the precondition, by name. -/
theorem reg_parts :
    (OffStack m0 SS (reg m0 .rcx) 24 ∧ (∀ i < 24, ¬σ0.own (off (reg m0 .rcx) i))) ∧
    (OffStack m0 SS (reg m0 .rsi) 24 ∧ (∀ i < 24, ¬σ0.own (off (reg m0 .rsi) i))) ∧
    (OffStack m0 SS (reg m0 .r8) 24 ∧ (∀ i < 24, ¬σ0.own (off (reg m0 .r8) i))) ∧
    (OffStack m0 SS tp (48 * cap) ∧ (∀ i < 48 * cap, ¬σ0.own (off tp i))) ∧
    (OffStack m0 SS nibA 16 ∧ (∀ i < 16, ¬σ0.own (off nibA i))) ∧
    (OffStack m0 SS jtA 28 ∧ (∀ i < 28, ¬σ0.own (off jtA i))) ∧
    Apart (reg m0 .rcx) 24 (reg m0 .rsi) 24 ∧ Apart (reg m0 .rcx) 24 (reg m0 .r8) 24 ∧
    Apart (reg m0 .rcx) 24 tp (48 * cap) ∧ Apart (reg m0 .rcx) 24 nibA 16 ∧ Apart (reg m0 .rcx) 24 jtA 28 ∧
    Apart (reg m0 .rsi) 24 (reg m0 .r8) 24 ∧ Apart (reg m0 .rsi) 24 tp (48 * cap) ∧
    Apart (reg m0 .r8) 24 tp (48 * cap) ∧ Apart (reg m0 .r8) 24 nibA 16 ∧ Apart (reg m0 .r8) 24 jtA 28 ∧
    Apart tp (48 * cap) nibA 16 ∧ Apart tp (48 * cap) jtA 28 := by
  obtain ⟨hall, hpw⟩ := h.regs
  have e : ∀ x ∈ ([(reg m0 .rcx, 24), (reg m0 .rsi, 24), (reg m0 .r8, 24), (tp, 48 * cap)] ++ pushTermsRodata :
      List (BitVec 64 × Nat)), OffStack m0 SS x.1 x.2 ∧ ∀ i < x.2, ¬σ0.own (off x.1 i) :=
    fun x hx => ⟨(hall x hx).1, (hall x hx).2.1⟩
  simp only [pushTermsRodata, jumpTableRegion, pushTermsTable, pushTermsJT, pushTermsArms, List.cons_append,
    List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, List.length_cons, List.length_nil] at hpw e
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2, hpw.1.1, hpw.1.2.1, hpw.1.2.2.1,
    hpw.1.2.2.2.1, hpw.1.2.2.2.2, hpw.2.1.1, hpw.2.1.2.1, hpw.2.2.1.1, hpw.2.2.1.2.1, hpw.2.2.1.2.2,
    hpw.2.2.2.1.1, hpw.2.2.2.1.2⟩

theorem stack : SS ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := stack_facts h.rt

/-- `X` is off the stack. -/
theorem x_off : ∀ a, Xv m0 tp cap a → ¬scratchRet m0 SS a := by
  obtain ⟨⟨⟨hnV, apV⟩, -⟩, -, -, ⟨⟨hnT, apT⟩, -⟩, -⟩ := h.reg_parts
  obtain ⟨hS0, hS1⟩ := h.stack
  intro a ha hs
  unfold scratchRet at hs
  unfold NoWrap at hnV hnT
  unfold Apart at apV apT
  rw [toNat_sub_ofNat hS0] at apV apT
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at hs
  rcases ha with ha | ha
  · rw [inRange_iff hnV] at ha; omega
  · rw [inRange_iff hnT] at ha; omega

/-- Bytes of a precondition region, apart from the `Vec` and the buffer: bytes the function only reads. -/
theorem mine_of {b : BitVec 64} {n : Nat} (hmap : Mapped m0.dmem b n) (ho : OffStack m0 SS b n)
    (hown : ∀ i < n, ¬σ0.own (off b i)) (hV : Apart b n (reg m0 .rcx) 24) (hT : Apart b n tp (48 * cap))
    {i : Nat} (hi : i < n) : MineF σ0 SS m0 (Xv m0 tp cap) (b + BitVec.ofNat 64 i) := by
  obtain ⟨⟨⟨hnV, -⟩, -⟩, -, -, ⟨⟨hnT, -⟩, -⟩, -⟩ := h.reg_parts
  refine mineF_of_region h.rt hmap ho hown (fun j hj hx => ?_) hi
  rcases hx with hx | hx
  · exact Apart.not_inRange hV ho.1 hnV hj hx
  · exact Apart.not_inRange hT ho.1 hnT hj hx

theorem mapped_vec : Mapped m0.dmem (reg m0 .rcx) 24 := fun i hi => by
  obtain ⟨⟨cp, h0, h8, h16, -⟩, -⟩ := h.terms
  rcases Nat.lt_or_ge i 8 with h1 | h1
  · exact UsizeAt.mapped' h0 h1
  rcases Nat.lt_or_ge i 16 with h2 | h2
  · exact field_mapped h1 h2 fun j hj => UsizeAt.mapped' h8 hj
  · exact field_mapped h2 (by omega) fun j hj => UsizeAt.mapped' h16 hj

theorem mapped_w : Mapped m0.dmem (reg m0 .rsi) 24 := fun i hi => by
  rw [h.hw i (by rw [eBytes_length]; exact hi)]; rfl

theorem mapped_k : Mapped m0.dmem (reg m0 .r8) 24 := fun i hi => by
  rw [h.hk i (by rw [eBytes_length]; exact hi)]; rfl

theorem mapped_nib : Mapped m0.dmem nibA 16 := fun i hi => by
  show (m0.dmem.get? ((Kraken.label! pushTermsTable.1).toBitVec + _)).isSome
  rw [h.tab.1 i (by simp [pushTermsTable, Statement.Bus.reduceNibbles]; omega)]; rfl

theorem mapped_jt : Mapped m0.dmem jtA 28 := fun i hi => by
  obtain ⟨v, hv, -⟩ := h.jt (i / 4) (by simp [pushTermsArms]; omega)
  have := hv.1 (i % 4) (by omega)
  rwa [addr_add, show 4 * (i / 4) + i % 4 = i by omega] at this

theorem mine_w {i : Nat} (hi : i < 24) : MineF σ0 SS m0 (Xv m0 tp cap) (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨-, ⟨ho, hown⟩, -, -, -, -, hVW, -, -, -, -, -, hWT, -⟩ := h.reg_parts
  exact h.mine_of h.mapped_w ho hown hVW.symm hWT hi

theorem mine_k {i : Nat} (hi : i < 24) : MineF σ0 SS m0 (Xv m0 tp cap) (reg m0 .r8 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, ⟨ho, hown⟩, -, -, -, -, hVK, -, -, -, -, -, hKT, -⟩ := h.reg_parts
  exact h.mine_of h.mapped_k ho hown hVK.symm hKT hi

theorem mine_nib {i : Nat} (hi : i < 16) : MineF σ0 SS m0 (Xv m0 tp cap) (nibA + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, ⟨ho, hown⟩, -, -, -, -, hVN, -, -, -, -, -, -, hTN, -⟩ := h.reg_parts
  exact h.mine_of h.mapped_nib ho hown hVN.symm hTN.symm hi

theorem mine_jt {i : Nat} (hi : i < 28) : MineF σ0 SS m0 (Xv m0 tp cap) (jtA + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, ⟨ho, hown⟩, -, -, -, -, hVJ, -, -, -, -, -, -, hTJ⟩ := h.reg_parts
  exact h.mine_of h.mapped_jt ho hown hVJ.symm hTJ.symm hi

/-- An input that is data memory at the entry is a byte the function only reads. -/
theorem mine_input {p : BitVec 64} (hp : inputs p) (hm : (m0.dmem.get? p).isSome) :
    MineF σ0 SS m0 (Xv m0 tp cap) p := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h.inp p hp
  exact ⟨hm, h1, h2, fun hx => hx.elim h3 h5⟩

/-- **The coordinate's bytes** are inputs, and bytes the function only reads. -/
theorem mine_coord {i : Nat} (hi : i < csize c) :
    MineF σ0 SS m0 (Xv m0 tp cap) (reg m0 .rdi + BitVec.ofNat 64 i) :=
  h.mine_input (inputs_of_needed h.cl fun _ hd => TCoordAt.mapped hd i hi) (TCoordAt.mapped h.coord i hi)

/-- A coordinate's bytes are not the constant's. -/
theorem coord_not_k {i : Nat} (hi : i < csize c) : ¬InRange (reg m0 .r8) 24 (reg m0 .rdi + BitVec.ofNat 64 i) :=
  (h.inp _ (inputs_of_needed h.cl fun _ hd => TCoordAt.mapped hd i hi)).2.2.2.1

end Facts

/-! ## The bytes a buffer may take -/

/-- A byte the terms' buffer may take: the runtime's at the entry, not data memory then, or the entry's buffer's. -/
def Src (σ0 : RtState) (m0 : MachineData) (tp : BitVec 64) (cap : Nat) (a : BitVec 64) : Prop :=
  σ0.own a ∨ Unm m0 a ∨ InRange tp (48 * cap) a

namespace Facts
variable [Kraken.Labels] {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}
  (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-- A buffer byte is off the stack. -/
theorem src_off {a : BitVec 64} (hs : Src σ0 m0 tp cap a) : ¬scratchRet m0 SS a := fun hr => by
  obtain ⟨hm, ho⟩ := stack_ok h.rt hr
  rcases hs with hs | hs | hs
  · exact ho hs
  · unfold Unm at hs; rw [Option.isNone_iff_eq_none.mp hs] at hm; cases hm
  · exact h.x_off a (.inr hs) hr

omit h [Kraken.Labels] in
/-- A buffer byte is no byte the function only reads. -/
theorem src_not_mine {a : BitVec 64} (hs : Src σ0 m0 tp cap a) (hm : MineF σ0 SS m0 (Xv m0 tp cap) a) : False := by
  rcases hs with hs | hs | hs
  · exact hm.2.1 hs
  · exact hm.not_unm hs
  · exact hm.2.2.2 (.inr hs)

/-- A buffer byte is not the `Vec`'s. -/
theorem src_not_vec {a : BitVec 64} (hs : Src σ0 m0 tp cap a) : ¬InRange (reg m0 .rcx) 24 a := fun hv => by
  obtain ⟨⟨⟨hnV, -⟩, hownV⟩, -, -, -, -, -, -, -, hVT, -⟩ := h.reg_parts
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hv
  rcases hs with hs | hs | hs
  · exact hownV i hi hs
  · have := h.mapped_vec i hi
    unfold Unm at hs; rw [Option.isNone_iff_eq_none.mp hs] at this; cases this
  · obtain ⟨-, -, -, ⟨⟨hnT, -⟩, -⟩, -⟩ := h.reg_parts
    exact Apart.not_inRange hVT hnV hnT hi hs

end Facts

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
