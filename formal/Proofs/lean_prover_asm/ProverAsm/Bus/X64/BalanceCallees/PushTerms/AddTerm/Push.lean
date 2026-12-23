module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Found
public import ProverAsm.Contract.Bus.BalanceCallees

/-!
# `leaf::add_term`: the push

No term of the source: `push_step` goes to the slot after the elements (`slot`) when the `Vec` has room,
else calls `RawVec<(Source, F192)>::grow_one` (`TermGrowOneSpec`), which returns to `grown`; `grown_step`
goes to the slot. Along it the buffer is `BufOk`: the entry's, or a block handed out of the runtime's
memory, memory that was not data memory, or the entry's buffer (`NewB`); the frame, the `Vec` and the
term are none of these (`Own0`), so a slot is apart from them (`slot_fresh`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (eq64 add64 sub64 load_usize df_leaf)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

/-! ## The buffer's bytes -/

/-- A byte the function holds of its own: data memory at the entry, none of the runtime's then, not the
entry's buffer. -/
def Own0 (σ0 : RtState) (m0 : MachineData) (tp : BitVec 64) (cap : Nat) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Xb tp cap a

/-- A buffer's bytes: the runtime's at the entry, not data memory then, or the entry's buffer. -/
def NewB (σ0 : RtState) (m0 : MachineData) (tp : BitVec 64) (cap : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i) ∨ Xb tp cap (b + BitVec.ofNat 64 i)

theorem Own0.not {σ0 : RtState} {m0 : MachineData} {tp : BitVec 64} {cap : Nat} {a : BitVec 64}
    (h : Own0 σ0 m0 tp cap a) (h' : σ0.own a ∨ Unm m0 a ∨ Xb tp cap a) : False := by
  rcases h' with h' | h' | h'
  · exact h.2.1 h'
  · have := h.1; unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
  · exact h.2.2 h'

/-- **A buffer is apart from bytes of the function's own.** -/
theorem NewB.apart {σ0 : RtState} {m0 : MachineData} {tp : BitVec 64} {cap : Nat} {b b2 : BitVec 64}
    {n n2 : Nat} (h : NewB σ0 m0 tp cap b n) (hn : 0 < n) (hn2 : 0 < n2)
    (h2 : ∀ j < n2, Own0 σ0 m0 tp cap (b2 + BitVec.ofNat 64 j)) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h1'⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h1'
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact (h2 j hj).not (hj' ▸ h i hi)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- The frame's, the `Vec`'s and the term's bytes are the function's own. -/
theorem regs_own0 (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) :
    (∀ j < 40, Own0 σ0 m0 tp cap (rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 j)) ∧
      (∀ j < 24, Own0 σ0 m0 tp cap (reg m0 .rdi + BitVec.ofNat 64 j)) ∧
      ∀ j < 48, Own0 σ0 m0 tp cap (reg m0 .rsi + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  have hk : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (entry.envAt 0 (g0 m0) m0).regions[r]? = some (b, n) →
      ∀ j < n, Own0 σ0 m0 tp cap (b + BitVec.ofNat 64 j) := fun hb j hj => by
    have h := entry_regOk (k := 0) hpre hb
    obtain ⟨hm, hno⟩ := h.facts hpre.2.1 hS (buf_off hpre) hj
    refine ⟨hm, fun ho => hno (.inl ho), fun hx => hno (.inr (.inr hx))⟩
  exact ⟨hk (r := 0) (by rw [entry_regions]; rfl), hk (r := 1) (by rw [entry_regions]; rfl),
    hk (r := 2) (by rw [entry_regions]; rfl)⟩

/-- The entry's buffer is a buffer. -/
theorem newB_entry (hpre : AddTermPre rt S σ0 ts t tp cap m0) : NewB σ0 m0 tp cap tp (48 * cap) := by
  intro i hi
  refine .inr (.inr ?_)
  obtain ⟨-, -, hnw, -, -⟩ := pre_buf hpre (by omega)
  rw [Xb, inRange_iff hnw, toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)]
  omega

/-- A buffer of `BufOk` is a buffer. -/
theorem BufOk.newB {σ : RtState} {d : MachineData} {tp' : BitVec 64} {cap' : Nat}
    (hpre : AddTermPre rt S σ0 ts t tp cap m0) (h : BufOk σ0 m0 ts tp cap S σ d tp' cap') :
    NewB σ0 m0 tp cap tp' (48 * cap') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hh⟩ := h
  rcases hh with ⟨rfl, rfl⟩ | hh
  · exact newB_entry hpre
  · intro i hi
    exact (hh.2.2 i hi).1

/-- **A slot of a buffer**, region 3 of `slot`, new. -/
theorem slot_fresh (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {g' : Nat → BitVec 64}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 32) (h5 : g' 5 = reg m0 .rdi) (h4 : g' 4 = reg m0 .rsi)
    {tp' : BitVec 64} {cap' j : Nat} (hj : j < cap') (hnb : NewB σ0 m0 tp cap tp' (48 * cap'))
    (hnw : NoWrap tp' (48 * cap')) {d : MachineData} (hmap : Mapped d.dmem tp' (48 * cap'))
    (h32 : g' 32 = tp' + BitVec.ofNat 64 (48 * j)) :
    Fresh2 m0 d (OutF σ0 S 32 m0 (Xb tp cap)) slot g' 3 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨oF, oV, oT⟩ := regs_own0 hS hpre
  obtain ⟨⟨hoR, -, -⟩, ⟨hoS, -, -⟩, -⟩ := pre_regions hpre
  unfold NoWrap at hnw
  have hb : (tp' + BitVec.ofNat 64 (48 * j)).toNat = tp'.toNat + 48 * j := toNat_add_ofNat _ _ (by omega)
  have hnbj : NewB σ0 m0 tp cap (tp' + BitVec.ofNat 64 (48 * j)) 48 := fun i hi => by
    rw [addr_add]; exact hnb _ (by omega)
  have hnwj : NoWrap (tp' + BitVec.ofNat 64 (48 * j)) 48 := by unfold NoWrap; omega
  have hreg : slot.regions g' = [(g' 17, 40), (g' 5, 24), (g' 4, 48), (g' 32, 48)] := rfl
  intro r hr b n hbr
  have hr3 : r = 3 := by
    have := regions_lt (B := slot.toCut) hbr
    have : slot.rs.length = 4 := rfl
    omega
  subst hr3
  rw [hreg] at hbr
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbr
  obtain ⟨rfl, rfl⟩ := hbr
  rw [h32]
  refine ⟨fun i hi => ?_, hnwj, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide : 3 ∈ slot.born) h,
    fun _ i hi => ?_⟩
  · rw [addr_add]; exact hmap _ (by omega)
  · rw [hreg] at hb2
    match r2, hb2 with
    | 0, hb2 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h17]
      exact hnbj.apart (by decide) (by decide) oF
    | 1, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h5]
      exact hnbj.apart (by decide) (by decide) oV
    | 2, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h4]
      exact hnbj.apart (by decide) (by decide) oT
    | 3, _ => exact absurd rfl hne
    | r2 + 4, hb2 => simp at hb2
  · rcases hnbj i hi with h | h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
    · exact .inl (.inr (.inr h))

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
