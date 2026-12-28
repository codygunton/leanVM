module

public import ProverX64V3Clmul.Execute.Links.Slot
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Link.Probe

/-!
# `link` under a run (x86-64): the insert slot's search on the machine

`slot_spec`: from the search's first group (`slot`) for the hash `h` in `hR`, the machine reaches the writes (`put`) with RDX `findInsertSlot`'s bucket and RSI its
control byte (`SlotDone`), memory and the registers of `Lay.sk` kept. A slot found through a small table's trailing bytes is full: the fix-up takes the lowest special
byte of the group at the control bytes (`RawTable.fixup`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Link

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime (WordAt RunCfg)
open ProverX64V3Clmul.Execute.Links
open ProverX64V3Clmul.Pool.Fixups (ctz_spec load0_eval and_mask_mod)

public section

variable {K V : Type} {L : Lay} {F a ctrl : BitVec 64} {t : RawTable K V} {st0 st : MachineData}

variable [Host] {E : RunCfg} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat}

/-- **From the slot's byte** (`byte`): its control byte read; a full one (through a small table's
trailing bytes) sends the machine through the fix-up to the lowest special byte of the group at the
control bytes. -/
theorem slot_tail (hp : Placed code k) (W : Walks code jt cuts L) (hA : SlotAt L F a ctrl t st0) (Q : GAcc E F a L.sz ctrl t.mask st0.dmem)
    {i0 : Nat} (hi0 : i0 ≤ t.mask) (hsmall : t.Full i0 → t.mask + 1 < 16) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + L.byte)) (hs : SameR L.sk st0 st.data)
    (hrdx : reg st.data .rdx = BitVec.ofNat 64 i0) :
    Eventually E.tr (fun st' ↦ SlotDone L k t st0 (t.fixup i0) st') st := by
  have hA' := SlotAt.of_same hA hs
  obtain ⟨hwf, hm, hload⟩ := byte_match hA' hi0 hrdx
  have hin : OIn E (lenv F a L.sz st.data [(ctrl + BitVec.ofNat 64 i0, 1)] [2]) := lenv_in Q.frame Q.self (.read fun i hi ↦ by rw [hs.mem]; exact Q.grp i0 hi0 i (by omega))
  have hlt := (t.ctrl i0).toNat_lt
  have hz := eval_zFull hlt hload
  refine walk_acc Q.ok hp W.byte hwf hin (by simp [Lay.byteE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · -- A full byte: the fix-up, through the group at `ctrl`.
    have O := OkAt.of hm1 hS
    simp only [CondsOk, AllOf, hz, decide_eq_true_eq, and_true] at hc
    have hs1 := leaf_same hwf O hA'.rsp hA'.r14
    have hs1' : SameR L.sk st0 st1.data := hs.trans (hs1.mono fun r hr ↦ by simp [hr])
    have hA1 := SlotAt.of_same hA hs1'
    have hfull : t.Full i0 := hc
    have hg0 := hA1.grpR 0 (Nat.zero_le _)
    have e0 : ctrl + BitVec.ofNat 64 0 = ctrl := BitVec.add_zero _
    let env2 := lenv F a L.sz st1.data [(ctrl + BitVec.ofNat 64 0, 16)] [2]
    have hwf2 : env2.WFRo := lenv_wf hA1.base (by simpa using hg0)
      (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 2) hro)
    have hin2 : OIn E env2 := lenv_in Q.frame Q.self (.read fun i hi ↦ by rw [hs1'.mem]; exact Q.grp 0 (Nat.zero_le _) i (by omega))
    have hb2 : env2.base 2 = ctrl := (lenv_base (r := 0) rfl).trans e0
    have hm2 : Match env2 L.fixS st1.data := by
      refine match_body (rs := [(ctrl + BitVec.ofNat 64 0, 16)]) (noSelf := false) ⟨rfl, trivial⟩
        hA1.rsp (fun _ ↦ hA1.r14) trivial ⟨?_, trivial⟩ ⟨?_, trivial⟩ trivial
      · show reg st1.data .rax = env2.base 2 + BitVec.ofInt 64 0
        rw [hb2, hA1.rax, ofInt0]
      · show ((Sym.bin .and .W64 (.ptr 2 0) (.lit 15)).eval env2).toNat < 1
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb2]
        rw [ofInt0, BitVec.toNat_and,
          show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        have := hA1.align
        omega
    have hbits := slot_bits hA1 (Nat.zero_le _)
    have h16 := hsmall hfull
    obtain ⟨e, he, hne⟩ := hA1.notFull
    obtain ⟨j0, hj0e, hj0⟩ := firstSpecial_isSome (t := t) (pos := 0) (j := e) (by omega)
      (by rw [Nat.zero_add]; exact hA1.shape.special he hne)
    obtain ⟨hj16, hsp⟩ := firstSpecial_some hj0
    have hj0m : j0 ≤ t.mask := by omega
    have hfix : t.fixup i0 = j0 := by simp [fixup, hfull, hj0]
    rw [hfix]
    set R := (topMask.eval env2).toNat with hRdef
    have hR0 : R ≠ 0 := by
      intro h0
      have := hbits j0
      rw [h0, Nat.zero_testBit] at this
      rw [Nat.zero_add] at hsp
      simp [hj16] at this
      omega
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec (topMask_lt (env := env2)) hR0
    have hctz : (BitVec.ofNat 32 R).ctz.toNat = j0 := by
      have := firstSpecial_of_bits hbits hbit hlow
      rw [hj0] at this
      exact (Option.some.inj this).symm
    refine walk_acc Q.ok hp W.fix hwf2 hin2 (by simp [Lay.fixE, AllOf, Stop.RetOk]) hpc1 hm2
      ⟨fun S hS st2 hm2' _ hpc2 ↦ ?_, trivial⟩
    have O2 := OkAt.of hm2' hS
    have hs2 : SameR L.sk st1.data st2.data := leaf_same hwf2 O2 hA1.rsp hA1.r14
    have hrdx2 : reg st2.data .rdx = BitVec.ofNat 64 j0 := by
      refine (O2.rv (.rdx, _) List.mem_cons_self).trans ?_
      simp only [Sym.eval, UnOp.apply]
      apply BitVec.eq_of_toNat_eq
      have hlow32 : low .W32 (topMask.eval env2) = BitVec.ofNat 32 R := by
        apply BitVec.eq_of_toNat_eq
        have := topMask_lt (env := env2)
        rw [toNat_low, ← hRdef]
        simp only [BitVec.toNat_ofNat, Width.bits]
      rw [hlow32, toNat_ext, hctz, BitVec.toNat_ofNat]
      omega
    have hA2 := SlotAt.of_same hA1 hs2
    obtain ⟨hwf3, hm3, hload3⟩ := byte_match hA2 hj0m hrdx2
    have hin3 : OIn E (lenv F a L.sz st2.data [(ctrl + BitVec.ofNat 64 j0, 1)] [2]) := lenv_in Q.frame Q.self (.read fun i hi ↦ by rw [hs2.mem, hs1'.mem]; exact Q.grp j0 hj0m i (by omega))
    refine walk_acc Q.ok hp W.fixB hwf3 hin3 (by simp [Lay.fixBE, AllOf, Stop.RetOk]) hpc2 hm3
      ⟨fun S hS st3 hm3' _ hpc3 ↦ ?_, trivial⟩
    have O3 := OkAt.of hm3' hS
    have hs3 := leaf_same hwf3 O3 hA2.rsp hA2.r14
    exact .done _ ⟨hpc3, (hs1'.trans hs2).trans (hs3.mono fun r hr ↦ by simp [hr]),
      (hs3.ks .rdx (by simp)).trans hrdx2, (O3.rv (.rsi, _) List.mem_cons_self).trans
        (eval_ctrlByte (t.ctrl j0).toNat_lt hload3)⟩
  · -- A special byte: the slot.
    have O := OkAt.of hm1 hS
    simp only [CondsOk, AllOf, hz, decide_eq_false_iff_not, and_true] at hc
    have hs1 := leaf_same hwf O hA'.rsp hA'.r14
    have hnf : ¬ t.Full i0 := hc
    have hfix : t.fixup i0 = i0 := by simp [fixup, hnf]
    rw [hfix]
    exact .done _ ⟨hpc1, hs.trans (hs1.mono fun r hr ↦ by simp [hr]),
      (hs1.ks .rdx (by simp)).trans hrdx, (O.rv (.rsi, _) List.mem_cons_self).trans
        (eval_ctrlByte hlt hload)⟩

/-- **The search's further groups** (`slotG`): `hR` the last group searched, `pos`, without a
special byte, RSI `stride + 16`: the machine reaches `slotFrom`'s slot. -/
theorem slot_loop (hp : Placed code k) (W : Walks code jt cuts L) (hA : SlotAt L F a ctrl t st0) (Q : GAcc E F a L.sz ctrl t.mask st0.dmem)
    {i : Nat} : ∀ fuel pos stride (st : MachineState), st.pc = Host.addrOf (k + L.slotG) →
      SameR L.sk st0 st.data → reg st.data L.hR = BitVec.ofNat 64 pos → pos ≤ t.mask →
      (reg st.data .rsi).toNat = (stride + 16) % 2 ^ 64 →
      (t.slotFrom fuel ((pos + stride + 16) &&& t.mask) (stride + 16)).map t.fixup = some i →
      Eventually E.tr (fun st' ↦ SlotDone L k t st0 i st') st
  | 0, _, _, _, _, _, _, _, _, h => by simp [slotFrom] at h
  | fuel + 1, pos, stride, st, hpc, hs, hhR, hpos, hrsi, hslot => by
    have hA' := SlotAt.of_same hA hs
    set nx := (pos + stride + 16) &&& t.mask with hnx
    have hnxm : nx ≤ t.mask := Nat.and_le_right
    have hgr := hA'.grpR nx hnxm
    let env := lenv F a L.sz st.data [(ctrl + BitVec.ofNat 64 nx, 16)] [2]
    have hwf : env.WFRo := lenv_wf hA'.base (by simpa using hgr)
      (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 2) hro)
    have hin : OIn E env := lenv_in Q.frame Q.self (.read fun i hi ↦ by rw [hs.mem]; exact Q.grp nx hnxm i (by omega))
    have hnxe : L.pos1.eval env = BitVec.ofNat 64 nx := by
      simp only [Lay.pos1, Sym.eval, BinOp.apply, low_W64, ext_W64]
      change (reg st.data .rsi + reg st.data L.hR) &&& reg st.data .rcx = _
      rw [hhR, hA'.rcx]
      apply BitVec.eq_of_toNat_eq
      have hpl : pos < 2 ^ 64 := Nat.lt_of_le_of_lt hpos hA'.maskLt
      rw [BitVec.toNat_and, BitVec.toNat_add, hrsi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA'.maskLt,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnxm hA'.maskLt), Nat.mod_eq_of_lt hpl,
        Nat.mod_add_mod, and_mask_mod hA'.maskLt, hnx]
      congr 1
      omega
    have hm : Match env L.slotGS st.data := by
      refine match_body (rs := [(ctrl + BitVec.ofNat 64 nx, 16)]) (noSelf := false) ⟨rfl, trivial⟩
        hA'.rsp (fun _ ↦ hA'.r14) trivial ⟨?_, trivial⟩ trivial trivial
      dsimp only
      rw [eval_mkAdd64, eval_mkBin, eval_mkAdd64, ofInt0, lenv_base (r := 0) rfl, ← hnxe]
      change reg st.data .rax + _ = _
      rw [hA'.rax]
      rfl
    have hz : (zeroOf topMask).not.eval env = !decide ((topMask.eval env).toNat = 0) :=
      congrArg (!·) (eval_zeroOf (env := env) topMask_lt)
    refine walk_acc Q.ok hp W.slotG hwf hin (by simp [Lay.slotGE, AllOf, Stop.RetOk]) hpc hm
      ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
    · -- A special byte: its slot.
      have O := OkAt.of hm1 hS
      simp only [CondsOk, AllOf, hz, Bool.not_eq_true', decide_eq_false_iff_not, and_true] at hc
      have hs1 : SameR L.sk st.data st1.data := leaf_same hwf O hA'.rsp hA'.r14
      obtain ⟨b, hfs, hidx⟩ := group_slot hA' hnxm hnxe hc
      have hsl : t.slotFrom (fuel + 1) nx (stride + 16) = some ((nx + b) &&& t.mask) := by
        simp only [slotFrom, hfs]
      rw [hsl, Option.map_some, Option.some.injEq] at hslot
      rw [← hslot]
      exact slot_tail hp W hA Q Nat.and_le_right (slot_small hA'.shape hnxm hfs) st1 hpc1
        (hs.trans hs1) ((O.rv (.rdx, _) List.mem_cons_self).trans hidx)
    · -- No special byte: the next group.
      have O := OkAt.of hm1 hS
      simp only [CondsOk, AllOf, hz, Bool.not_eq_false', decide_eq_true_eq, and_true] at hc
      have hs1 : SameR L.sk st.data st1.data := leaf_same hwf O hA'.rsp hA'.r14
      have hfs : t.firstSpecial nx = none := firstSpecial_of_zero (fun j ↦ by
        have := slot_bits hA' hnxm j
        rwa [show (topMask.eval _).toNat = 0 from hc] at this)
      have hsl : t.slotFrom (fuel + 1) nx (stride + 16) =
          t.slotFrom fuel ((nx + (stride + 16) + 16) &&& t.mask) (stride + 16 + 16) := by
        simp only [slotFrom, hfs]
      rw [hsl] at hslot
      refine slot_loop hp W hA Q fuel nx (stride + 16) st1 hpc1 (hs.trans hs1)
        ((O.rv (L.hR, L.pos1) (by simp)).trans hnxe) hnxm ?_ hslot
      rw [O.rv (.rsi, _) List.mem_cons_self]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      change (BitVec.ofNat 64 16 + reg st.data .rsi).toNat = _
      rw [BitVec.toNat_add, hrsi, BitVec.toNat_ofNat]
      omega

/-- **The insert slot's search** (`slot`) for the hash `h` in `hR`: the machine reaches the writes
with `findInsertSlot`'s slot in RDX. -/
theorem slot_spec (hp : Placed code k) (W : Walks code jt cuts L) (st : MachineState)
    (hA : SlotAt L F a ctrl t st.data) (Q : GAcc E F a L.sz ctrl t.mask st.data.dmem) (hpc : st.pc = Host.addrOf (k + L.slot)) {h i : Nat}
    (_hh : h < 2 ^ 64) (hhR : reg st.data L.hR = BitVec.ofNat 64 h)
    (hslot : t.findInsertSlot h = some i) :
    Eventually E.tr (fun st' ↦ SlotDone L k t st.data i st') st := by
  set pos := h &&& t.mask with hposd
  have hpos : pos ≤ t.mask := Nat.and_le_right
  have hgr := hA.grpR pos hpos
  let env := lenv F a L.sz st.data [(ctrl + BitVec.ofNat 64 pos, 16)] [2]
  have hwf : env.WFRo := lenv_wf hA.base (by simpa using hgr)
    (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 2) hro)
  have hin : OIn E env := lenv_in Q.frame Q.self (.read fun i hi ↦ Q.grp pos hpos i hi)
  have hposE : L.pos0.eval env = BitVec.ofNat 64 pos := by
    simp only [Lay.pos0, Sym.eval, BinOp.apply, low_W64, ext_W64]
    change reg st.data L.hR &&& reg st.data .rcx = _
    rw [hhR, hA.rcx, ← BitVec.ofNat_and]
  have hm : Match env L.slotS st.data := by
    refine match_body (rs := [(ctrl + BitVec.ofNat 64 pos, 16)]) (noSelf := false) ⟨rfl, trivial⟩
      hA.rsp (fun _ ↦ hA.r14) trivial ⟨?_, trivial⟩ trivial trivial
    dsimp only
    rw [eval_mkAdd64, eval_mkBin, ofInt0, lenv_base (r := 0) rfl, ← hposE]
    change reg st.data .rax + _ = _
    rw [hA.rax]
    rfl
  have hz : (zeroOf topMask).eval env = decide ((topMask.eval env).toNat = 0) :=
    eval_zeroOf (env := env) topMask_lt
  unfold findInsertSlot at hslot
  refine walk_acc Q.ok hp W.slot hwf hin (by simp [Lay.slotE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · -- No special byte: the further groups.
    have O := OkAt.of hm1 hS
    simp only [CondsOk, AllOf, hz, decide_eq_true_eq, and_true] at hc
    have hs1 : SameR L.sk st.data st1.data := leaf_same hwf O hA.rsp hA.r14
    have hfs : t.firstSpecial pos = none := firstSpecial_of_zero (fun j ↦ by
      have := slot_bits hA hpos j
      rwa [show (topMask.eval _).toNat = 0 from hc] at this)
    have hsl : t.slotFrom (t.mask + 1) pos 0 =
        t.slotFrom t.mask ((pos + 0 + 16) &&& t.mask) (0 + 16) := by
      simp only [slotFrom, hfs]
    rw [← hposd, hsl] at hslot
    refine slot_loop hp W hA Q t.mask pos 0 st1 hpc1 hs1
      ((O.rv (L.hR, L.pos0) (by simp)).trans hposE) hpos ?_ hslot
    rw [O.rv (.rsi, _) List.mem_cons_self]
    rfl
  · -- A special byte: its slot.
    have O := OkAt.of hm1 hS
    simp only [CondsOk, AllOf, hz, decide_eq_false_iff_not, and_true] at hc
    have hs1 : SameR L.sk st.data st1.data := leaf_same hwf O hA.rsp hA.r14
    obtain ⟨b, hfs, hidx⟩ := group_slot hA hpos hposE hc
    have hsl : t.slotFrom (t.mask + 1) pos 0 = some ((pos + b) &&& t.mask) := by
      simp only [slotFrom, hfs]
    rw [← hposd, hsl, Option.map_some, Option.some.injEq] at hslot
    rw [← hslot]
    exact slot_tail hp W hA Q Nat.and_le_right (slot_small hA.shape hpos hfs) st1 hpc1 hs1
      ((O.rv (.rdx, _) List.mem_cons_self).trans hidx)

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Link
