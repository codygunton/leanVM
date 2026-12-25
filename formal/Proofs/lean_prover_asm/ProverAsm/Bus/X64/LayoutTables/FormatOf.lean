module

public import ProverAsm.Bus.X64.LayoutTables.Contract
import ProverAsm.Bus.X64.Kit
import ProverAsm.Model.Shim.Basic
import ProverAsm.Runtime.Fragment
import Common.ByteArray
import ProverAsm.Heavy

/-!
# `tables`' `format!` contract from `FormatInnerSpec` (x86-64)

`FormatSpec` (`format!("{}_{}", s, n)`, `format!("out_{}", n)`) is an instance of the one contract
`ProverAsm.Runtime.FormatInnerSpec`, at any larger stack budget: `formatSpec_of_inner`.

`formatInner_spec` (`ProverAsm/Runtime/X64/Fmt/Spec.lean`) proves `FormatInnerSpec` from the pinned code.
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout.Verifier (displayUsize)
open ProverAsm.Runtime.Fragment (not_scratchRet_of_offStack)

set_option Elab.async false

public section

/-! ## The templates and the texts -/

/-- The template's pieces. -/
@[expose] def FmtShape.pieces : FmtShape → List FmtPiece
  | .pair _ => [.arg, .lit [0x5f], .arg]
  | .lit p => [.lit p.toUTF8.toList, .arg]

/-- The arguments' texts. -/
@[expose] def FmtShape.texts (n : Nat) : FmtShape → List (List UInt8)
  | .pair s => [s.toUTF8.toList, (displayUsize n).toUTF8.toList]
  | .lit _ => [(displayUsize n).toUTF8.toList]

theorem FmtShape.template_eq (sh : FmtShape) : fmtTemplate sh.pieces = sh.template := by
  cases sh with
  | pair s => show fmtTemplate [.arg, .lit [0x5f], .arg] = fmtPairTemplate; decide +kernel
  | lit p =>
    show UInt8.ofNat p.toUTF8.toList.length :: (p.toUTF8.toList ++ [0xc0, 0]) = _
    rw [String.length_toList_toUTF8]
    rfl

theorem FmtShape.pieces_ok {sh : FmtShape} (h : sh.Ok) : ∀ p ∈ sh.pieces, p.ok = true := by
  intro p hp
  cases sh with
  | pair s =>
    simp only [FmtShape.pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  | lit q =>
    have hl : 0 < q.utf8ByteSize ∧ q.utf8ByteSize < 64 := h
    simp only [FmtShape.pieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine decide_eq_true ?_
      rw [String.length_toList_toUTF8]
      omega
    · rfl

/-- The bytes of two strings one after the other. -/
private theorem utf8_append (a b : String) : (a ++ b).toUTF8.toList = a.toUTF8.toList ++ b.toUTF8.toList := by
  simp only [ProverAsm.Model.Shim.ByteArray.toList_eq, String.toUTF8_eq_toByteArray, String.toByteArray_append,
    ByteArray.toList_data_append]

theorem FmtShape.text_eq (sh : FmtShape) (n : Nat) :
    fmtText sh.pieces (sh.texts n) = (sh.result n).toUTF8.toList := by
  cases sh with
  | pair s =>
    show s.toUTF8.toList ++ ([0x5f] ++ ((displayUsize n).toUTF8.toList ++ [])) =
      (s ++ "_" ++ displayUsize n).toUTF8.toList
    rw [utf8_append, utf8_append, show "_".toUTF8.toList = [0x5f] by decide +kernel, List.append_nil,
      List.append_assoc]
  | lit p =>
    show p.toUTF8.toList ++ ((displayUsize n).toUTF8.toList ++ []) = (p ++ displayUsize n).toUTF8.toList
    rw [utf8_append, List.append_nil]

/-! ## The memory read -/

private theorem mapped_append {d : DataMem} {a : BitVec 64} {n k : Nat} (h : Mapped d a n)
    (h' : Mapped d (a + BitVec.ofNat 64 n) k) : Mapped d a (n + k) := fun i hi ↦ by
  rcases Nat.lt_or_ge i n with hn | hn
  · exact h i hn
  · have := h' (i - n) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this

private theorem mapped_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi ↦ by
  rw [h i hi]
  rfl

/-- What `FormatInnerPre` asks of a range the call reads, from what `FormatPre` states of it. -/
private theorem read_ok {S : Nat} {σ : RtState} {m : MachineData} {out a : BitVec 64} {n : Nat} (hst : StackOk m S)
    (hout : NoWrap out 24) (hm : Mapped m.dmem a n)
    (h : OffStack m S a n ∧ (∀ i < n, ¬ σ.own (off a i)) ∧ Apart out 24 a n) :
    Mapped m.dmem a n ∧ NoWrap a n ∧ ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m S (a + BitVec.ofNat 64 i) ∧ ¬ InRange out 24 (a + BitVec.ofNat 64 i) := by
  obtain ⟨ho, hown, hap⟩ := h
  have hap' : Apart a n out 24 := by
    unfold Apart at hap ⊢
    omega
  have hin : ∀ i < n, InRange a n (a + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  exact ⟨hm, ho.1, fun i hi ↦ ⟨hown i hi, not_scratchRet_of_offStack hst ho (hin i hi),
    Apart.not_inRange hap' ho.1 hout hi⟩⟩

/-! ## The contract -/

variable [Host] {rt : Runtime} {S S0 : Nat} {σ : RtState} {sh : FmtShape} {n : Nat}

/-- **`FormatPre` gives `FormatInnerPre`** at the shape's pieces and texts. -/
theorem formatInnerPre_of {m : MachineData} (h : FormatPre rt S σ sh n m) :
    ∃ args, FormatInnerPre rt S σ sh.pieces args (sh.texts n) m := by
  obtain ⟨reads, hok, hrt, hdf, htm, hargs, hmo, ⟨hreg, -⟩, hrd, hev, hfc, hfr⟩ := h
  obtain ⟨⟨hnw, hap⟩, hown, hgot⟩ := hreg _ List.mem_cons_self
  have hst : StackOk m S := hrt.1
  have e : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e24 : ∀ x : BitVec 64, x + 16#64 + 8#64 = off x 24 := fun x ↦ BitVec.add_assoc x 16#64 8#64
  have hout : Mapped m.dmem (reg m .rdi) 24 ∧ NoWrap (reg m .rdi) 24 ∧
      (∀ p, InRange (reg m .rdi) 24 p → ¬ σ.own p) ∧ GotApart (reg m .rdi) 24 ∧
      Apart (reg m .rdi) 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    refine ⟨hmo, hnw, fun p hp ↦ ?_, hgot, hap⟩
    obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    exact hown i hi
  have htl := read_ok hst hnw (mapped_of_bytes htm) (hrd _ List.mem_cons_self)
  have hcon : ∀ r ∈ fmtConstRegions, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
      ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧
        ¬ InRange (reg m .rdi) 24 (r.1 + BitVec.ofNat 64 i) := fun r hr ↦
    read_ok hst hnw (hfr r hr).1 (hfr r hr).2
  have htm' : BytesAt m.dmem (reg m .rsi) (fmtTemplate sh.pieces) := by
    rw [sh.template_eq]
    exact htm
  rw [← sh.template_eq] at htl
  have w := @ProverAsm.Bus.X64.wordAt_of_usizeAt
  cases sh with
  | pair s =>
    obtain ⟨ps, q, pn, rfl, a0, a8, a16, a24, p0, p8, hs, hn⟩ := hargs
    have ma : Mapped m.dmem (reg m .rdx) 32 :=
      mapped_append (n := 16) (k := 16) (mapped_append (n := 8) (k := 8) (w a0).1 (w a8).1)
        (mapped_append (n := 8) (k := 8) (w a16).1 (by
          show Mapped m.dmem (off (reg m .rdx) 16 + 8#64) 8
          rw [show off (reg m .rdx) 16 + 8#64 = off (reg m .rdx) 24 from e24 _]
          exact (w a24).1))
    have mp : Mapped m.dmem ps 16 := mapped_append (n := 8) (k := 8) (w p0).1 (w p8).1
    have mq : Mapped m.dmem q s.utf8ByteSize := by
      rw [← String.length_toList_toUTF8]
      exact mapped_of_bytes hs
    refine ⟨[.str ps.toNat q.toNat s.utf8ByteSize, .usize pn.toNat], hrt, hdf, hev, FmtShape.pieces_ok hok, rfl,
      htm', ⟨w a0, ⟨_, List.mem_cons_self, w a8⟩, ?_, w a16, ⟨_, List.mem_cons_self, ?_⟩, ?_, trivial⟩, hfc, hout,
      fun r hr ↦ ?_⟩
    · show WordAt _ _ _ _ ∧ WordAt _ _ _ _ ∧ _ ∧ BytesAt _ _ _
      rw [e, e]
      exact ⟨w p0, w p8, String.length_toList_toUTF8 s, hs⟩
    · rw [e24]
      exact w a24
    · refine ⟨n, ?_, rfl⟩
      rw [e]
      exact w hn
    · simp only [FmtArg.reads, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil, e, List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | hr
      · exact htl
      · exact read_ok hst hnw ma (hrd (reg m .rdx, 32) (by simp))
      · exact read_ok hst hnw mp (hrd (ps, 16) (by simp))
      · exact read_ok hst hnw mq (hrd (q, s.utf8ByteSize) (by simp))
      · exact read_ok hst hnw (w hn).1 (hrd (pn, 8) (by simp))
      · exact hcon r hr
  | lit p =>
    obtain ⟨pn, rfl, a0, a8, hn⟩ := hargs
    have ma : Mapped m.dmem (reg m .rdx) 16 := mapped_append (n := 8) (k := 8) (w a0).1 (w a8).1
    refine ⟨[.usize pn.toNat], hrt, hdf, hev, FmtShape.pieces_ok hok, rfl, htm',
      ⟨w a0, ⟨_, List.mem_cons_self, w a8⟩, ?_, trivial⟩, hfc, hout, fun r hr ↦ ?_⟩
    · refine ⟨n, ?_, rfl⟩
      rw [e]
      exact w hn
    · simp only [FmtArg.reads, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil, e, List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | hr
      · exact htl
      · exact read_ok hst hnw ma (hrd (reg m .rdx, 16) (by simp))
      · exact read_ok hst hnw (w hn).1 (hrd (pn, 8) (by simp))
      · exact hcon r hr

/-- **`FormatInnerPost` gives `FormatPost`** at the shape's text. -/
theorem formatPost_of {m m' : MachineData}
    (h : FormatInnerPost rt S σ (fmtText sh.pieces (sh.texts n)) m m') : FormatPost rt S σ sh n m m' := by
  obtain ⟨hdf, σ', eb, cap, ptr, hpost, hno, ⟨c0, c8, c16, hle, hcap, hptr, hby⟩, heb, hlive, hhand, hhk⟩ := h
  rw [sh.text_eq, String.length_toList_toUTF8] at c16 hle
  rw [sh.text_eq] at hby
  have u := @ProverAsm.Bus.X64.usizeAt_of_wordAt
  have hb : (Buf.mk cap ptr).block 1 = eb := by
    rcases heb with ⟨h0, he⟩ | ⟨h0, he⟩ <;> simp [Buf.block, h0, he]
  refine ⟨σ', ⟨cap, ptr⟩, hpost, ⟨u c0 (Nat.lt_trans hcap (by decide)), u c8 ptr.isLt, u c16 (by omega), hle, hcap,
    hptr, hby⟩, ?_, ?_, hdf, hhk⟩
  · rw [hb]
    refine ⟨hhand, ?_, List.Perm.of_eq hlive⟩
    rcases heb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  · rintro p ⟨r, hr, hp⟩
    rw [List.mem_singleton] at hr
    subst hr
    exact hno p hp

/-- **`FormatSpec` from the one contract**, at any larger stack budget. -/
theorem formatSpec_of_inner (hle : S0 ≤ S) (h : FormatInnerSpec rt S0) : FormatSpec rt S := by
  intro σ sh n m hm
  obtain ⟨args, hp⟩ := formatInnerPre_of hm
  exact Eventually.mono (FormatInnerSpec.up h hle σ _ args _ m hp) fun _ hs ↦
    hs.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, formatPost_of c⟩

#guard_axioms formatSpec_of_inner

end

end ProverAsm.Bus.X64.LayoutTables
