module

public import ProverX64V3Clmul.Shim.ProveExec.Entry
public import ProverAsm.Contract.Layout.X64

/-!
# `cpu::prove_execution` at directive 69: what the layout's fragment needs

`At69.layoutPre`: the state at 69 is one that the `layout_of` fragment (`Contract.Layout.LayoutOfFragSpec`, stage 5)
starts from, at the runtime's state of the entry. `LayoutPre` is what that takes of the entry besides `HeadPre`: RSP
`8` modulo `16`, as at any call; the live blocks off the call's stack; the program's length data memory apart from the
stack, the runtime, the GOT slots, the result and the execution; and the sizes that a run and a program have. The bound
on the program's length (`progLe`) comes from `Program::new`, which refuses a program of more than `2^MAX_LOG_BYTECODE`
instructions, the verifier's `30`: its producer is `StartProgram.len` (`Shim/StartLen.lean`, with the proof of
`Program::new`).
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Shim.Drop

@[expose] public section

/-- **What the layout's fragment needs of the entry `m`**, with `N` bytes of stack, besides `HeadPre`. -/
structure LayoutPre [Kraken.Labels] (N : Nat) (σ : RtState) (m : MachineData) : Prop where
  align : (rspOf m).toNat % 16 = 8
  live : StackOffLive σ (rspOf m - BitVec.ofNat 64 (hF.P + 8)) (hF.P + 8)
  map : Mapped m.dmem (off (reg m .rsi) 16) 8
  noWrap : NoWrap (off (reg m .rsi) 16) 8
  off_ : ∀ i < 8, ¬ σ.own (off (off (reg m .rsi) 16) i) ∧ ¬ scratchRet m N (off (off (reg m .rsi) 16) i)
  got : GotApart (off (reg m .rsi) 16) 8
  res : Apart (off (reg m .rsi) 16) 8 (reg m .rdi) 296
  exec : Apart (off (reg m .rsi) 16) 8 (reg m .rdx) 296
  progLe : (wordOf m.dmem (off (reg m .rsi) 16) 8).log2 ≤ 31
  memLe : (wordOf m.dmem (off (reg m .rdx) 24) 8).log2 ≤ 32
  rowsLe : ∀ t < 6, wordOf m.dmem (off (reg m .rdx) (80 + 32 * t)) 8 ≤ 2 ^ 30

/-- A region of the caller's: data memory that does not wrap around, none of the runtime's, off the call's stack and
the GOT slots. -/
structure Clean [Kraken.Labels] (N : Nat) (σ : RtState) (m : MachineData) (r : Blk) : Prop where
  map : Mapped m.dmem r.1 r.2
  noWrap : NoWrap r.1 r.2
  off_ : ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m N (r.1 + BitVec.ofNat 64 i)
  got : GotApart r.1 r.2

end

/-! ## The frame, for any frame -/

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState}

theorem Clean.within {N : Nat} {m : MachineData} {r : Blk} (h : Clean N σ m r) {p : BitVec 64} {n : Nat}
    (hw : Within p n r.1 r.2) : Clean N σ m (p, n) := by
  have hin : ∀ i < n, ∃ j < r.2, p + BitVec.ofNat 64 i = r.1 + BitVec.ofNat 64 j := fun i hi ↦ by
    obtain ⟨e, hj⟩ := inRange_eq_add (hw.inRange h.noWrap hi)
    exact ⟨_, hj, e⟩
  refine ⟨fun i hi ↦ ?_, hw.noWrap h.noWrap, fun i hi ↦ ?_, gotApart_within hw h.noWrap h.got⟩
  · obtain ⟨j, hj, e⟩ := hin i hi
    show (m.dmem.get? (p + BitVec.ofNat 64 i)).isSome = true
    rw [e]; exact h.map j hj
  · obtain ⟨j, hj, e⟩ := hin i hi
    show ¬ σ.own (p + BitVec.ofNat 64 i) ∧ ¬ scratchRet m N (p + BitVec.ofNat 64 i)
    rw [e]; exact h.off_ j hj

section
variable {F : Fr} {objs all : List Blk} {m0 d : MachineData} (V : Pre F rt S σ objs all m0)
  (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F.P)
include V hd

theorem rsp_num : (rspOf d).toNat = (rspOf m0).toNat - F.P := by
  have hT := V.T
  rw [hd]; exact KeccakGkr.toNat_sub_of_le (by omega)

/-- The stack below the frame is the call's. -/
theorem low_in {q : BitVec 64} (hq : scratchRet d (S + 8) q) : scratchRet m0 (S + F.P + 8) q := by
  have hT := V.T
  have htop := V.top
  have h1 := rsp_num V hd
  rw [scratchRet_iff (by omega) (by omega)] at hq
  rw [scratchRet_iff hT htop]
  omega

/-- The frame's locals and a call's return slot below them are on the call's stack. -/
theorem local_in {q : BitVec 64} (hq : InRange (rspOf d - BitVec.ofNat 64 8) (F.L + 8) q) :
    scratchRet m0 (S + F.P + 8) q := by
  have hT := V.T
  have htop := V.top
  have hL := V.ok.loc
  have h1 := rsp_num V hd
  rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
  rw [scratchRet_iff hT htop]
  omega

theorem local_noWrap : (rspOf d).toNat + F.L ≤ 2 ^ 64 ∧ 8 ≤ (rspOf d).toNat := by
  have hT := V.T
  have htop := V.top
  have hL := V.ok.loc
  have h1 := rsp_num V hd
  omega

/-- **A slot of the frame**: off the stack below, and on the call's stack. -/
theorem slot_off {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ F.L) (h0 : 0 < n) :
    OffStack d (S + 8) (off (rspOf d) o) n ∧
      ∀ q, InRange (off (rspOf d) o) n q → InRange (rspOf d - BitVec.ofNat 64 8) (F.L + 8) q := by
  have hT := V.T
  have htop := V.top
  have hL := V.ok.loc
  have h1 := rsp_num V hd
  have hx : (off (rspOf d) o).toNat = (rspOf d).toNat + o := KeccakGkr.toNat_add_of_lt (by omega)
  refine ⟨⟨by unfold NoWrap; omega, ?_⟩, fun q hq ↦ ?_⟩
  · unfold Apart
    rw [KeccakGkr.toNat_sub_of_le (by omega), hx]
    omega
  · rw [inRange_num hx (by omega)] at hq
    rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)]
    omega

/-- **A region of the caller's** is off the stack at 69, and apart from the frame. -/
theorem clean_off {r : Blk} (h : Clean (S + F.P + 8) σ m0 r) (h0 : 0 < r.2) :
    OffStack d (S + 8) r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ InRange (rspOf d - BitVec.ofNat 64 8) (F.L + 8) q := by
  have hT := V.T
  have htop := V.top
  have h1 := rsp_num V hd
  have hb : ∀ q, InRange r.1 r.2 q → ¬ scratchRet m0 (S + F.P + 8) q := fun q hq ↦ by
    obtain ⟨e, hi⟩ := inRange_eq_add hq
    rw [e]; exact (h.off_ _ hi).2
  refine ⟨⟨h.noWrap, apart_of_off h.noWrap ?_ h0 (Nat.succ_pos _) fun i hi hq ↦ (h.off_ i hi).2 (low_in V hd hq)⟩,
    fun q hq hq' ↦ hb q hq (local_in V hd hq')⟩
  unfold NoWrap
  rw [KeccakGkr.toNat_sub_of_le (by omega)]
  omega

/-- The live blocks are off the frame's locals and the return slot, as they are off the frame. -/
theorem live_off (h : StackOffLive σ (rspOf m0 - BitVec.ofNat 64 (F.P + 8)) (F.P + 8)) :
    StackOffLive σ (rspOf d - BitVec.ofNat 64 8) (F.L + 8) := fun b hb ↦ by
  have hT := V.T
  have hL := V.ok.loc
  have h1 := rsp_num V hd
  have := h b hb
  unfold Apart at this ⊢
  rw [KeccakGkr.toNat_sub_of_le (by omega)] at this ⊢
  omega

end

/-! ## The fragment's precondition -/

variable {a : RunMem} {B : BitVec 64 → Nat} {m d : MachineData}

/-- **The layout's fragment starts from the state at 69**: `LayoutOfFragPre` at the runtime's state of the entry, with
the `S + 8` bytes of stack that are below the frame. -/
theorem At69.layoutPre (h : HeadPre rt S σ a B m) (hL : LayoutPre (S + hF.P + 8) σ m) (hA : At69 m d) :
    LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d := by
  have V := h.run
  have hd := hA.rsp
  have hsi : reg d .rsi = reg m .rsi := hA.args .rsi (by simp)
  have hex : execAt d = reg m .rdx := by
    show BitVec.ofNat 64 (wordOf d.dmem (off (rspOf d) 192) 8) = _
    exact ofNat_word hA.exec
  -- the caller's regions, as at the entry
  have hobj : ∀ o ∈ [((reg m .rdx, 296) : Blk), (reg m .rcx, 24), (reg m .rdi, 296)], Clean (S + hF.P + 8) σ m o :=
    fun o ho ↦ by obtain ⟨h1, h2, h3, h4⟩ := V.obj o ho; exact ⟨h1, h2, h3, h4⟩
  have cE := hobj (reg m .rdx, 296) (by simp)
  have cR := hobj (reg m .rdi, 296) (by simp)
  have cP : Clean (S + hF.P + 8) σ m (off (reg m .rsi) 16, 8) := ⟨hL.map, hL.noWrap, hL.off_, hL.got⟩
  have wE : Within (off (reg m .rdx) 24) 224 (reg m .rdx) 296 := within_add cE.noWrap (by decide) (by decide)
  have wR : Within (reg m .rdi) 16 (reg m .rdi) 296 := ⟨Nat.le_refl _, Nat.add_le_add_left (by decide) _⟩
  have cE' := cE.within wE
  have cR' := cR.within wR
  have hER : Apart (reg m .rdx) 296 (reg m .rdi) 296 := by
    have hp := V.objsApart
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
    exact hp.1.2
  -- a byte off the call's stack is as at the entry
  have same : ∀ {q : BitVec 64}, ¬ scratchRet m (S + hF.P + 8) q → d.dmem.get? q = m.dmem.get? q := fun hq ↦
    hA.same _ fun hf ↦ hq (scratch_ret (frame_in V hf))
  have word : ∀ {r : Blk}, Clean (S + hF.P + 8) σ m r → ∀ {o : Nat}, o + 8 ≤ r.2 →
      wordOf d.dmem (off r.1 o) 8 = wordOf m.dmem (off r.1 o) 8 := fun {r} hr {o} ho ↦ wordOf_eq_of fun i hi ↦ by
    rw [off, add_add_ofNat]
    exact same (hr.off_ (o + i) (by omega)).2
  have hreads : proveLayoutOfLoc.reads d = [(off (reg m .rsi) 16, 8), (off (reg m .rdx) 24, 224)] := by
    show [(off (reg d .rsi) 16, 8), (off (execAt d) 24, 224)] = _
    rw [hsi, hex]
  have hres : proveLayoutOfLoc.result d = reg m .rdi := hA.r14
  have hmap : ∀ {r : Blk}, Clean (S + hF.P + 8) σ m r → Mapped d.dmem r.1 r.2 := fun hr i hi ↦ hA.kept _ (hr.map i hi)
  have e0 : off (off (reg m .rsi) 16) 0 = off (reg m .rsi) 16 := BitVec.add_zero _
  obtain ⟨hnw, h8⟩ := local_noWrap V hd
  have hstk : ∀ {q : BitVec 64}, scratchRet m (S + hF.P + 8) q → ¬ σ.own q ∧ (d.dmem.get? q).isSome = true := fun hq ↦
    ⟨(h.stack hq).1, hA.kept _ (h.stack hq).2⟩
  have hgot : ∀ {b : BitVec 64} {n : Nat}, (∀ q, InRange b n q → scratchRet m (S + hF.P + 8) q) → GotApart b n :=
    fun hs l hl i hi hq ↦ V.pre.2.2.2.2.2 l hl i hi (hs _ hq)
  -- the frame's two slots
  have sL := slot_off V hd (o := 2432) (n := 208) (by decide) (by decide) (by decide)
  have sR := slot_off V hd (o := 480) (n := 48) (by decide) (by decide) (by decide)
  have slot : ∀ {o n : Nat}, (OffStack d (S + 8) (off (rspOf d) o) n ∧
      ∀ q, InRange (off (rspOf d) o) n q → InRange (rspOf d - BitVec.ofNat 64 8) (hF.L + 8) q) →
      OffStack d (S + 8) (off (rspOf d) o) n ∧ (∀ i < n, ¬ σ.own (off (off (rspOf d) o) i)) ∧
        GotApart (off (rspOf d) o) n := fun {o n} hs ↦
    ⟨hs.1, fun i hi ↦ (hstk (q := off (off (rspOf d) o) i) (local_in V hd (hs.2 _ (NativeRustcX64.inRange_lt hi)))).1,
      hgot fun q hq ↦ local_in V hd (hs.2 q hq)⟩
  have reg_ : ∀ {r : Blk}, Clean (S + hF.P + 8) σ m r → 0 < r.2 →
      OffStack d (S + 8) r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 := fun hr h0 ↦
    ⟨(clean_off V hd hr h0).1, fun i hi ↦ (hr.off_ i hi).1, hr.got⟩
  have ap : ∀ {o n : Nat} {r : Blk}, (OffStack d (S + 8) (off (rspOf d) o) n ∧
      ∀ q, InRange (off (rspOf d) o) n q → InRange (rspOf d - BitVec.ofNat 64 8) (hF.L + 8) q) → 0 < n →
      Clean (S + hF.P + 8) σ m r → 0 < r.2 → Apart (off (rspOf d) o) n r.1 r.2 := fun {o n r} hs hn hr h0 ↦
    apart_of_off hs.1.1 hr.noWrap hn h0 fun i hi hq ↦
      (clean_off V hd hr h0).2 _ hq (hs.2 (off (rspOf d) o + BitVec.ofNat 64 i) (NativeRustcX64.inRange_lt hi))
  have hLR : Apart (off (rspOf d) 2432) 208 (off (rspOf d) 480) 48 := by
    have hnw' : (rspOf d).toNat + 2888 ≤ 2 ^ 64 := hnw
    unfold Apart
    rw [show (off (rspOf d) 2432).toNat = (rspOf d).toNat + 2432 from KeccakGkr.toNat_add_of_lt (by omega),
      show (off (rspOf d) 480).toNat = (rspOf d).toNat + 480 from KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  refine ⟨hA.df, ?_, ⟨h8, hnw, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, live_off V hd hL.live⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hT := V.T
    have hP : hF.P = 2936 := rfl
    have := hL.align
    rw [rsp_num V hd, hP]
    rw [hP] at hT
    omega
  · -- the frame is data memory
    refine (hstk (local_in V hd (q := rspOf d + BitVec.ofNat 64 i) ?_)).2
    have hi' : i < 2888 := hi
    have hnw' : (rspOf d).toNat + 2888 ≤ 2 ^ 64 := hnw
    show InRange (rspOf d - BitVec.ofNat 64 8) (2888 + 8) _
    rw [inRange_num (KeccakGkr.toNat_sub_of_le h8) (by omega), KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  · exact (hstk (local_in V hd (NativeRustcX64.inRange_lt hi))).1
  · exact hgot fun q hq ↦ local_in V hd hq
  · exact RtPre.of_push (j := hF.P) (S := S + 8) (σ := σ)
      (show RtPre rt (S + 8 + hF.P) σ m by rw
          [show S + 8 + hF.P = S + hF.P + 8 by omega]; exact V.pre) hd hA.kept hA.same
  · rw [hreads]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hmap cP
    · exact hmap cE'
  · rw [hres]; exact hmap cR'
  · rw [hreads, hres]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl) | rfl | rfl
      · exact slot sL
      · exact slot sR
      · exact reg_ cR' (Nat.succ_pos _)
      · exact reg_ cP (Nat.succ_pos _)
      · exact reg_ cE' (Nat.succ_pos _)
    · simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      have p := @ap
      exact ⟨⟨hLR, p sL (Nat.succ_pos _) cR' (Nat.succ_pos _), p sL (Nat.succ_pos _) cP (Nat.succ_pos _),
          p sL (Nat.succ_pos _) cE' (Nat.succ_pos _)⟩,
        ⟨p sR (Nat.succ_pos _) cR' (Nat.succ_pos _), p sR (Nat.succ_pos _) cP (Nat.succ_pos _),
          p sR (Nat.succ_pos _) cE' (Nat.succ_pos _)⟩,
        ⟨wR.apart (apart_symm hL.res), wR.apart (wE.apart' (apart_symm hER))⟩, wE.apart' hL.exec⟩
  · rw [hreads, hres]
    rintro p ⟨r, hr, hp⟩ ⟨r', hr', hp'⟩
    rw [List.mem_singleton] at hr'
    subst hr'
    have hin : InRange (rspOf d - BitVec.ofNat 64 8) (hF.L + 8) p := by
      have hnw' : (rspOf d).toNat + 2888 ≤ 2 ^ 64 := hnw
      have hp2 : InRange (rspOf d) 2888 p := hp'
      rw [Runtime.inRange_iff hnw'] at hp2
      show InRange (rspOf d - BitVec.ofNat 64 8) (2888 + 8) _
      rw [inRange_num (KeccakGkr.toNat_sub_of_le h8) (by omega)]
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (clean_off V hd cR' (Nat.succ_pos _)).2 p hp hin
    · exact (clean_off V hd cP (Nat.succ_pos _)).2 p hp hin
    · exact (clean_off V hd cE' (Nat.succ_pos _)).2 p hp hin
  · show (wordOf d.dmem (off (reg d .rsi) 16) 8).log2 ≤ 31
    have := word cP (o := 0) (show 0 + 8 ≤ 8 by decide)
    rw [e0] at this
    rw [hsi, this]
    exact hL.progLe
  · show (wordOf d.dmem (off (execAt d) 24) 8).log2 ≤ 32
    rw [hex, word cE (show 24 + 8 ≤ 296 by decide)]
    exact hL.memLe
  · intro i hi
    show (Vector.ofFn fun t : Fin 6 ↦ wordOf d.dmem (rowCountAt d t.val) 8)[i] ≤ 2 ^ 30
    rw [Vector.getElem_ofFn]
    show wordOf d.dmem (off (execAt d) (80 + 32 * i)) 8 ≤ 2 ^ 30
    rw [hex, word cE (show 80 + 32 * i + 8 ≤ 296 by omega)]
    exact hL.rowsLe i hi

end

#guard_axioms At69.layoutPre

end ProverX64V3Clmul.Shim.ProveExec
