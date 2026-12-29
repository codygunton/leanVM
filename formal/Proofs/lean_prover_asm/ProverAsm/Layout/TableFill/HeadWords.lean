module

public import ProverAsm.Layout.TableFill.Tls
public import ProverAsm.Layout.TableFill.Run

/-!
# `Table::fill`: from the cut at `__tls_get_addr`'s return to `AtHead`

At a cut `B` with the head's regions (`rsH`): a word that `B` states in its frame (`b_usize`), as a frame address
(`b_ptr`) or a ghost (`b_var`).
`now_of_tls`: the runtime and the pool since the entry, after the call. `topSaved_of`: the frame's top. `env_frame`: a
byte range of the frame above the
site's slots is one of the job's environment (`EnvIn.frame`). `at_filled`: `filled` at the cut.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Layout.FnSite (SiteC FnC FrW inRange_split)
open ProverAsm.Contract.Layout

public section

/-- A `usize` below `256 ^ m` is the word of its low `m` bytes. -/
theorem wordAt_usize {d : DataMem} {a : BitVec 64} {v m : Nat} (h : UsizeAt d a v) (hm : m ≤ 8)
    (hv : v < 256 ^ m) : WordAt d a m v :=
  wordAt_of_digits hv fun i hi => by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i (by omega)]
    simp only [Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

/-- The frame's bottom at the head, `8` bytes above the cuts' frame region. -/
theorem fb_add [Kraken.Labels] (O : Offs) (c : Call) (x : Nat) :
    rspOf c.m0 - BitVec.ofNat 64 O.fsz + 8#64 + BitVec.ofNat 64 x = fb O c + BitVec.ofNat 64 (x + 8) := by
  rw [BitVec.add_assoc, BitVec.add_comm (8#64), show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add]

section
variable [Host] {k : Nat} {O : Offs} {c : Call} {B : Cut2} (hB : B.rs = rsH O)
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 →
      Prop)}
  (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P g st rel)
include hB hA

theorem b_base0 (d : MachineData) : (B.envAt k g d).base 0 = fb O c := by
  rw [rsH_base (B := B) hB g d (r := 0) (j := 17) (n := O.fsz + 8) rfl]
  exact eq_sub_of_add_eq hA.fixed.base

omit hB in
/-- **A word the cut knows** in region `r`. -/
theorem b_usizeR {r o : Nat} {v : Sym} (hw : (⟨r, o, 8, v⟩ : Write) ∈ B.words) :
    UsizeAt st.data.dmem ((B.envAt k g st.data).base r + BitVec.ofNat 64 o) (v.eval (B.envAt k g st.data)).toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => by
    rw [addr_add]
    exact hA.m.known _ hw i hi

/-- **A frame word the cut knows.** -/
theorem b_usize {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ B.words) :
    UsizeAt st.data.dmem (fb O c + BitVec.ofNat 64 o) (v.eval (B.envAt k g st.data)).toNat := by
  have h := b_usizeR hA hw
  rwa [b_base0 hB hA] at h

/-- **A frame word the cut knows to be a frame address.** -/
theorem b_ptr {o x : Nat} {z : Int} (hw : (⟨0, o, 8, .ptr 0 z⟩ : Write) ∈ B.words)
    (hz : BitVec.ofInt 64 z = BitVec.ofNat 64 x) :
    WordAt st.data.dmem (fb O c + BitVec.ofNat 64 o) 8 (fb O c + BitVec.ofNat 64 x).toNat := by
  have h := b_usize hB hA hw
  rw [show (Sym.ptr 0 z).eval (B.envAt k g st.data) = (B.envAt k g st.data).base 0 + BitVec.ofInt 64 z from rfl,
    b_base0 hB hA, hz] at h
  exact wordAt_usize h le_rfl (BitVec.isLt _)

/-- **A frame word the cut knows to be a ghost.** -/
theorem b_var {o j : Nat} (hw : (⟨0, o, 8, .var j⟩ : Write) ∈ B.words) :
    UsizeAt st.data.dmem (fb O c + BitVec.ofNat 64 o) (g j).toNat :=
  b_usize hB hA hw

/-- **The frame's top**, from the cut's saved words. -/
theorem topSaved_of {C : FnC} (hf : C.fsz = O.fsz) (h56 : 56 ≤ O.fsz) (hsv : ∀ w ∈ savedWords O, w ∈ B.words) :
    TopSaved C c (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) st.data.dmem := by
  have key : ∀ {o j : Nat}, (⟨0, o + 8, 8, .var j⟩ : Write) ∈ savedWords O →
      BitVec.ofNat 64 (wordOf st.data.dmem (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64 + BitVec.ofNat 64 o) 8) = g j :=
          fun {o j} h => by
    rw [hf, fb_add, wordOf_usizeAt (b_var hB hA (hsv _ h)), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have pos : ∀ x, x ≤ 48 → C.fsz - (x + 8) + 8 = O.fsz - x := fun x hx => by omega
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [FnC.saved, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (key (j := 1) (by rw [pos 48 (by decide)]; simp [savedWords])).trans (hA.fixed.regs .rbx)
    · exact (key (j := 12) (by rw [pos 40 (by decide)]; simp [savedWords])).trans (hA.fixed.regs .r12)
    · exact (key (j := 13) (by rw [pos 32 (by decide)]; simp [savedWords])).trans (hA.fixed.regs .r13)
    · exact (key (j := 14) (by rw [pos 24 (by decide)]; simp [savedWords])).trans (hA.fixed.regs .r14)
    · exact (key (j := 15) (by rw [pos 16 (by decide)]; simp [savedWords])).trans (hA.fixed.regs .r15)
    · exact (key (j := 7) (by rw [pos 8 (by decide)]; simp [savedWords])).trans (hA.fixed.regs .rbp)
  · rw [key (j := 16) (by rw [pos 0 (by decide)]; simp [savedWords]), hA.fixed.ret]
    rfl

end

section
variable [Host] {k : Nat} {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

theorem frame_nw' {x n : Nat} (hxn : x + n ≤ O.fsz + 8) : NoWrap (fb O c + BitVec.ofNat 64 x) n := by
  have h := frame_nw he hS (O := O)
  unfold NoWrap at h ⊢
  by_cases hn : n = 0
  · subst hn; omega
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A range of the frame above the site's slots.** -/
theorem env_frame {C : SiteC} (hf : C.fsz = O.fsz) {x n : Nat} (hx : 8 ≤ x) (hsl : ∀ s ∈ C.frW, s.1 + s.2 + 8 ≤ x)
    (hxn : x + n ≤ O.fsz)
    {p : BitVec 64} (hp : InRange (fb O c + BitVec.ofNat 64 x) n p) :
    InRange (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) C.fsz p ∧ ¬ FrW C
        (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) p := by
  obtain ⟨i, hi, rfl⟩ := inRange_split hp
  have hnw := frame_nw he hS (O := O)
  have e : fb O c + BitVec.ofNat 64 x + BitVec.ofNat 64 i =
        rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64 + BitVec.ofNat 64 (x + i - 8) := by
    rw [hf, fb_add, addr_add, show x + i - 8 + 8 = x + i by omega]
  refine ⟨by rw [e]; exact inRange_ofLt (by omega), fun ⟨s, hs, hin⟩ => ?_⟩
  have h1 := hsl s hs
  obtain ⟨j, hj, h2⟩ := inRange_split hin
  rw [hf, fb_add, addr_add, addr_add] at h2
  have h3 := congrArg BitVec.toNat h2
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h3
  omega

/-- **Where memory differs from the entry's at a cut with the head's regions**: the stack, `filled`, the runtime's
memory, what was unmapped. -/
theorem cut_frame {B : Cut2} (hsh : HeadShape O B) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P g st rel) :
    SameOutside c.m0.dmem st.data.dmem fun q => scratch c.m0 c.S q ∨ InRange (off c.ctx 96) 8 q ∨ c.σ.own q ∨
        (c.m0.dmem.get? q).isNone := by
  have h0 := he.rtPre.1.1
  have h1 := he.rtPre.1.2.1
  have hfb := fb_toNat he hS (O := O)
  have scr : ∀ {q : BitVec 64}, (rspOf c.m0).toNat - c.S ≤ q.toNat → q.toNat < (rspOf c.m0).toNat →
      scratch c.m0 c.S q := fun a b => by
    unfold scratch
    rw [Sym.inRange_iff (by rw [ProverAsm.Bus.X64.LayoutTables.rsp_sub h0]; omega),
        ProverAsm.Bus.X64.LayoutTables.rsp_sub h0]
    omega
  refine fun q hn => hA.frame q ?_
  rintro (h | h | (h | h) | h)
  · obtain ⟨x, hx, b, sz, hb, a1, a2⟩ := h
    rcases hsh.dirty x hx with rfl | rfl
    · obtain ⟨f1, f2⟩ := frame_of_inLim hA.fixed (by rw [hsh.rs]; rfl) ⟨_, List.mem_singleton_self _, b, sz, hb, a1, a2⟩
      exact hn (.inl (scr (by omega) (by omega)))
    · have hb10 : (B.envAt k g st.data).base 10 = b := Env.base_eq hb
      rw [base10 hA hsh.rs hsh.al] at hb10
      subst hb10
      exact hn (.inr (.inl ((inRange_iff (he.wsNw (off c.ctx 96, 8) (by simp [Call.ws]) (Nat.succ_pos _))).mpr
          ⟨by simpa using a1, by simpa using a2⟩)))
  · exact h
  · exact hn (.inr (.inr (.inl h)))
  · rw [inRange_iff (by rw [ProverAsm.Bus.X64.LayoutTables.rsp_sub h0]; omega),
        ProverAsm.Bus.X64.LayoutTables.rsp_sub h0] at h
    exact hn (.inl (scr (by omega) (by omega)))
  · exact hn (.inr (.inr (.inr h)))

/-- **The runtime and the pool after `__tls_get_addr`'s call.** -/
theorem now_of_tls {B : Cut2} (hsh : HeadShape O B) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat →
    BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P g st (rtRel c.σ.own)) {Sr res : Nat}
        (hT : AfterTls c Sr res g st.data) :
    ∃ σc, Now c σc c.sc.lines st.data.dmem := by
  obtain ⟨d1, σ', ⟨-, hk1, hs1⟩, hpost, hlive, -, hhole, -⟩ := hT
  exact ⟨σ', Now.start he hpost hlive hhole hk1 hs1 hA.kept.off (cut_frame he hS hsh hA)⟩

/-- **`IN_TASK` is clear** at a cut with the head's regions. -/
theorem it_of_tls {B : Cut2} (hsh : HeadShape O B) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P g st rel) :
        WordAt st.data.dmem c.it 1 0 :=
  he.inTask.of_agree fun i hi => cut_frame he hS hsh hA _ fun h => by
    have hin : InRange c.it 1 (c.it + BitVec.ofNat 64 i) := inRange_ofLt hi
    have hu := (he.wsUse _ ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), hin⟩).1
    rcases h with h | h | h | h
    · exact hu.stack (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact filled_off he h hin
    · exact hu.off.1 h
    · exact not_none hu.mapped h

end

#guard_axioms ProverAsm.Layout.TableFill.now_of_tls
#guard_axioms ProverAsm.Layout.TableFill.topSaved_of

end

end ProverAsm.Layout.TableFill
