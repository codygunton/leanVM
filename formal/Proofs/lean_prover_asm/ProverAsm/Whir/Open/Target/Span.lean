module

public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Whir.Rec.Kit.Frame
public import Bridge.ProverX64V3Clmul.Code.Runtime.EnteredSpanDrop
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.EnteredSpanDrop
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The drop of a `tracing` span of no subscriber (x86-64)

`span_spec`: `drop_glue::<EnteredSpan>` of a span whose first word is 2, which says that no subscriber took it, pushes five registers and returns. It writes only below RSP.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Runtime.EnteredSpanDrop (code)

set_option Elab.async false

@[expose] public section

/-- The function's symbol. -/
def spanLabel : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCse17wdnk3MrT_7tracing4span11EnteredSpanECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

/-- The stack that the function needs on this path: five pushes. -/
abbrev spanStack : Nat := 40

/-- **A span of no subscriber** at RDI, off the function's stack. -/
def SpanPre (m : MachineData) : Prop := StackOk m spanStack ∧ WordAt m.dmem (reg m .rdi) 8 2 ∧ NoWrap (reg m .rdi) 8 ∧ Apart (reg m .rdi) 8 (rspOf m - BitVec.ofNat 64 spanStack) (spanStack + 8)

/-- The function's return: memory changed only on its stack. -/
def SpanPost (m m' : MachineData) : Prop := SameOutside m.dmem m'.dmem (scratch m spanStack) ∧ Kept m.dmem m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

/-- The entry: region 0 is the stack with the return address, region 1 the span's first word. Ghosts: 19 to 23 the registers that are pushed, 24 the return address, 25 is RBP. -/
def atS : Cut2 where
  i := 0
  rs := [(17, 48), (18, 8)]
  regs := [(.rsp, .ptr 0 40), (.rdi, .ptr 1 0), (.r15, .var 19), (.r14, .var 20), (.r13, .var 21), (.r12, .var 22), (.rbx, .var 23), (.rbp, .var 25)]
  words := [⟨0, 40, 8, .var 24⟩, ⟨1, 0, 8, .lit 2⟩]
  ro := [1]

/-- The ghosts' values for the entry state `m` with the return address `v`. -/
def spanG (m : MachineData) (v : BitVec 64) (j : Nat) : BitVec 64 :=
  ([rspOf m - BitVec.ofNat 64 40, reg m .rdi, reg m .r15, reg m .r14, reg m .r13, reg m .r12, reg m .rbx, v, reg m .rbp]).getD (j - 17) 0

/-- The function's jumps on this path. -/
def jtS : List (Nat × Nat) := [(8, 47)]

sym_walk wS := run code jtS [] 0 atS.S

end

public section

variable [Host] {k : Nat}

omit [Host] in
theorem saved_of {r : Reg64} (P : Reg64 → Prop) (h : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], P r) (hr : calleeSaved r = true) : P r := by
  cases r <;> first | exact absurd hr (by decide) | exact h _ (by simp)

/-- **The entry state meets the template.** -/
theorem span_entry {m : MachineData} (h : SpanPre m) {v : BitVec 64} (hv : WordAt m.dmem (rspOf m) 8 v.toNat) :
    (atS.envAt k (spanG m v) m).WFRo ∧ Match (atS.envAt k (spanG m v) m) atS.S m := by
  obtain ⟨hstk, h2, hw, hap⟩ := h
  have h1 : 40 ≤ (rspOf m).toNat := hstk.1
  have h3 := hstk.2.1
  have hb : (rspOf m - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 40 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have hrs : atS.regions (spanG m v) = [(rspOf m - BitVec.ofNat 64 40, 48), (reg m .rdi, 8)] := rfl
  refine ⟨wf_of (by
    rw [hrs]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hstk.2.2, by show (rspOf m - BitVec.ofNat 64 40).toNat + 48 ≤ _; omega⟩
    · exact ⟨h2.1, hw⟩) (by
    rw [hrs]
    exact List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hap.symm, List.pairwise_singleton _ _⟩),
    Cut2.match_of (fun p hp' ↦ ?_) (fun w hw' i hi ↦ ?_) (fun p hp' ↦ by cases hp') (fun p hp' ↦ by cases hp') (fun p hp' ↦ by cases hp') fun p hp' ↦ by cases hp'⟩
  · simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (BitVec.sub_add_cancel (rspOf m) _).symm
    · exact (BitVec.add_zero _).symm
    all_goals rfl
  · simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · show m.dmem.get? (rspOf m - BitVec.ofNat 64 40 + BitVec.ofNat 64 (40 + i)) = some (Sym.byteOf v i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      exact known_word hv hi
    · show m.dmem.get? (reg m .rdi + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf (2#64) i)
      rw [Nat.zero_add]
      exact known_word (v := 2#64) h2 hi

/-- **The function's one leaf.** -/
theorem span_leaf {m : MachineData} (h1 : 40 ≤ (rspOf m).toNat) {v : BitVec 64} (hv : WordAt m.dmem (rspOf m) 8 v.toNat) (hwf : (atS.envAt k (spanG m v) m).WFRo) {st' : MachineState}
    (hl : (⟨[], wS.S0, .ret (.var 24)⟩ : Leaf).Holds (atS.envAt k (spanG m v) m) k st') : st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ SpanPost m st'.data := by
  have hb : (rspOf m - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 40 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have h3 := (rspOf m).isLt
  have hlim : writesWithin wS.S0 [(0, 0, 40)] = true := by decide +kernel
  have rg : ∀ (r : Reg64) (x : Sym), wS.S0.reg r = some x → reg st'.data r = x.eval (atS.envAt k (spanG m v) m) := fun _ _ h ↦ hl.1.regs _ _ h
  refine ⟨hl.2.2.trans (LibcWitness.retOf_word hv).symm, (rg .rsp (.ptr 0 48) (by decide +kernel)).trans ?_, ⟨(hl.1.sameOutside_within hwf hlim).mono fun q ⟨p, hp', b, n, hb', h4, h5⟩ ↦ ?_,
    hl.1.kept_ro hwf, fun r hr ↦ ?_, hl.1.df⟩⟩
  · show rspOf m - BitVec.ofNat 64 40 + BitVec.ofNat 64 48 = _
    rw [show (48 : Nat) = 40 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [List.mem_singleton] at hp'
    subst hp'
    have hb' : some (rspOf m - BitVec.ofNat 64 40, 48) = some (b, n) := hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have h4 : (rspOf m - BitVec.ofNat 64 40).toNat + 0 ≤ q.toNat := h4
    have h5 : q.toNat < (rspOf m - BitVec.ofNat 64 40).toNat + 40 := h5
    exact (inRange_iff (a := q) (x := rspOf m - BitVec.ofNat 64 40) (n := 40) (by rw [hb]; omega)).mpr (by omega)
  · refine saved_of (fun r ↦ reg st'.data r = reg m r) (fun r hr ↦ ?_) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rg .rbx (.var 23) (by decide +kernel)
    · exact rg .rbp (.var 25) (by decide +kernel)
    · exact rg .r12 (.var 22) (by decide +kernel)
    · exact rg .r13 (.var 21) (by decide +kernel)
    · exact rg .r14 (.var 20) (by decide +kernel)
    · exact rg .r15 (.var 19) (by decide +kernel)

/-- The function's address. -/
theorem span_addr (hp : Placed code k) : Kraken.label! spanLabel = Host.addrOf k := hp.label (j := 0) rfl

omit [Host] in
/-- The return address's word. -/
theorem ret_word {m : MachineData} (h : StackOk m 40) : ∃ v : BitVec 64, WordAt m.dmem (rspOf m) 8 v.toNat := by
  have hra : Mapped m.dmem (rspOf m) 8 := fun i hi ↦ by
    have := h.2.2 (40 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  refine ⟨word m.dmem (rspOf m), ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_⟩
  rw [get?_of_word hra hi]
  unfold NativeRustcX64.Sym.byteOf
  rw [Nat.pow_mul]

/-- **The drop of a span of no subscriber.** -/
theorem span_spec (hp : Placed code k) : Spec (Kraken.label! spanLabel) SpanPre SpanPost := fun m hP ↦ by
  obtain ⟨v, hv⟩ := ret_word hP.1
  obtain ⟨hwf, hm⟩ := span_entry (k := k) hP hv
  rw [span_addr hp]
  exact walk_from (A := atS) (st := ⟨m, Host.addrOf k⟩) hp wS rfl hwf hm ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _ (span_leaf hP.1.1 hv hwf hl), trivial⟩

end

end ProverAsm.Whir.Open.Target

#guard_axioms ProverAsm.Whir.Open.Target.span_spec
