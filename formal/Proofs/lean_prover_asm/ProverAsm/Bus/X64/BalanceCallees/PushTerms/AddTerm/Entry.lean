module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Inv
public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Walks
public import ProverAsm.Commit.X64.Mem

/-!
# `leaf::add_term`: the entry

The entry state's facts (`pre_*`), the entry cut (`entry_at`) and its walk (`entry_step`): an empty `Vec`
to `push`, else the loop of the term's source's kind, its first element.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverX64V3Clmul.Bus.LeafAddTerm
open ProverAsm.Commit.X64 (toNat_sub_ofNat wfro_of)

set_option Elab.async false

@[expose] public section

/-- A `usize`'s value is its bytes'. -/
theorem usize_unique {d : DataMem} {a : BitVec 64} {v w : Nat} (hv : UsizeAt d a v) (hw : UsizeAt d a w) :
    v = w := by
  have h1 := ProverAsm.Bus.X64.word_of_usizeAt hv
  have h2 := ProverAsm.Bus.X64.word_of_usizeAt hw
  have := congrArg BitVec.toNat (h1.symm.trans h2)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv.1, Nat.mod_eq_of_lt hw.1] at this

/-- A `usize` is data memory. -/
theorem UsizeAt.mapped {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : Mapped d a 8 :=
  fun i hi => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]; rfl

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- The `Vec`'s words at the entry, and its length within its capacity. -/
theorem pre_vec (h : AddTermPre rt S σ0 ts t tp cap m0) :
    UsizeAt m0.dmem (reg m0 .rdi) cap ∧ UsizeAt m0.dmem (off (reg m0 .rdi) 8) tp.toNat ∧
      UsizeAt m0.dmem (off (reg m0 .rdi) 16) ts.size ∧ ts.size ≤ cap ∧ cap < 2 ^ 63 ∧ tp ≠ 0 ∧
      tp.toNat % 8 = 0 := by
  obtain ⟨-, -, ⟨⟨c, hc, hp, hl, hle, hc63, h0, h8⟩, -⟩, hcap, -⟩ := h
  have := usize_unique hc hcap
  subst this
  exact ⟨hc, hp, hl, hle, hc63, h0, h8⟩

/-- The buffer, when the capacity is positive: live, data memory, not wrapping, below `2 ^ 63` bytes. -/
theorem pre_buf (h : AddTermPre rt S σ0 ts t tp cap m0) (hc : 0 < cap) :
    (tp, 48 * cap) ∈ σ0.live ∧ Mapped m0.dmem tp (48 * cap) ∧ NoWrap tp (48 * cap) ∧
      48 * cap < 2 ^ 63 ∧ tp.toNat + 48 * cap < 2 ^ 64 := by
  obtain ⟨-, hrt, -, -, hl, -⟩ := h
  have hb : (tp, 48 * cap) ∈ σ0.live := hl.resolve_left (by omega)
  obtain ⟨hm, hnw, -, h63, -, hend⟩ := hrt.2.2.1.2.2 _ hb
  exact ⟨hb, hm, hnw, h63, hend⟩

/-- The elements at the entry. -/
theorem pre_elt (h : AddTermPre rt S σ0 ts t tp cap m0) {i : Nat} (hi : i < ts.size) :
    TermAt m0.dmem (off tp (48 * i)) ts[i] :=
  h.2.2.1.2 i hi

end


/-! ## Arithmetic of the executor -/

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

/-- `48 · len` as the entry forms it, `(len << 4) + (len << 4) · 2`. -/
theorem r9_val (x : BitVec 64) :
    x <<< 4 + x <<< 4 * BitVec.ofNat 64 2 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- `48 x` as `leaq (x,x,2); shlq $4` forms it. -/
theorem t48_val (x : BitVec 64) :
    (x + x * BitVec.ofNat 64 2) <<< 4 = BitVec.ofNat 64 (48 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- A byte of a range apart from another is not in it. -/
theorem not_inRange_of_apart {a b : BitVec 64} {n m i : Nat} (hap : Apart a n b m) (hna : NoWrap a n)
    (hnb : NoWrap b m) (hi : i < n) : ¬InRange b m (a + BitVec.ofNat 64 i) := by
  unfold Apart at hap
  unfold NoWrap at hna hnb
  rw [inRange_iff hnb, toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## The entry cut -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 32 []

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 32 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 32 r

/-- The entry's regions: the frame, the `Vec`, the term. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 32, 40), (reg m0 .rdi, 24), (reg m0 .rsi, 48)] := by
  show [(g0 m0 17, 40), (g0 m0 5, 24), (g0 m0 4, 48)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, show (4 : Nat) = Reg64.rsi.idx from rfl, g0_reg, g0_reg]

/-- The buffer is off the stack. -/
theorem buf_off (h : AddTermPre rt S σ0 ts t tp cap m0) : ∀ a, Xb tp cap a → ¬scratchRet m0 S a := by
  obtain ⟨-, hrt, -, -, -, -, -, ⟨hall, -⟩⟩ := h
  obtain ⟨⟨hnw, hap⟩, -, -⟩ := hall (tp, 48 * cap) (by simp)
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  intro a hx hs
  unfold Apart at hap
  unfold NoWrap at hnw
  simp only at hap hnw
  rw [Xb, inRange_iff hnw] at hx
  unfold scratchRet at hs
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at hs
  rw [toNat_sub_ofNat hS0] at hap
  omega

/-- The `Vec`, the term and the buffer: off the stack, none of the runtime's, apart. -/
theorem pre_regions (h : AddTermPre rt S σ0 ts t tp cap m0) :
    (OffStack m0 S (reg m0 .rdi) 24 ∧ (∀ i < 24, ¬σ0.own (off (reg m0 .rdi) i)) ∧ GotApart (reg m0 .rdi) 24) ∧
    (OffStack m0 S (reg m0 .rsi) 48 ∧ (∀ i < 48, ¬σ0.own (off (reg m0 .rsi) i)) ∧ GotApart (reg m0 .rsi) 48) ∧
    (OffStack m0 S tp (48 * cap) ∧ (∀ i < 48 * cap, ¬σ0.own (off tp i)) ∧ GotApart tp (48 * cap)) ∧
    Apart (reg m0 .rdi) 24 (reg m0 .rsi) 48 ∧ Apart (reg m0 .rdi) 24 tp (48 * cap) ∧
    Apart (reg m0 .rsi) 48 tp (48 * cap) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨hall, hpw⟩⟩ := h
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw
  exact ⟨hall (reg m0 .rdi, 24) (by simp), hall (reg m0 .rsi, 48) (by simp), hall (tp, 48 * cap) (by simp),
    hpw.1.1, hpw.1.2, hpw.2.1⟩

omit [Host] in
/-- Three `usize`s make 24 bytes of data memory. -/
theorem mapped24 {d : DataMem} {a : BitVec 64} {x y z : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d (off a 8) y)
    (hz : UsizeAt d (off a 16) z) : Mapped d a 24 := fun i hi => by
  have h3 : ∀ {o v}, UsizeAt d (off a o) v → ∀ j < 8, (d.get? (a + BitVec.ofNat 64 (o + j))).isSome :=
    fun {o v} hv j hj => by rw [← addr_add]; exact UsizeAt.mapped hv j hj
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i) with hi8 | hi16 | hi24
  · have := h3 (o := 0) (v := x) (by simpa [Statement.Commit.off] using hx) i hi8; simpa using this
  · have := h3 hy (i - 8) (by omega); rwa [show 8 + (i - 8) = i by omega] at this
  · have := h3 hz (i - 16) (by omega); rwa [show 16 + (i - 16) = i by omega] at this

/-- The entry's regions are the function's: the frame, and bytes it only reads. -/
theorem entry_regOk (h : AddTermPre rt S σ0 ts t tp cap m0) {d : MachineData} {r : Nat} {b : BitVec 64}
    {n : Nat} (hb : (entry.envAt k (g0 m0) d).regions[r]? = some (b, n)) :
    RegOk σ0 S m0 (Xb tp cap) 32 b n := by
  obtain ⟨⟨hoR, hnR, -⟩, ⟨hoS, hnS, -⟩, ⟨hoB, -, -⟩, -, apRB, apSB⟩ := pre_regions h
  obtain ⟨hw0, hw8, hw16, -⟩ := pre_vec h
  rw [entry_regions] at hb
  match r, hb with
  | 0, hb =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inl ⟨rfl, rfl⟩
  | 1, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr fun i hi => mineF_of_region h.2.1 (mapped24 hw0 hw8 hw16) hoR hnR
      (fun j hj => not_inRange_of_apart apRB hoR.1 hoB.1 hj) hi
  | 2, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact .inr fun i hi => mineF_of_region h.2.1 h.2.2.2.2.2.2.1 hoS hnS
      (fun j hj => not_inRange_of_apart apSB hoS.1 hoB.1 hj) hi
  | r + 3, hb => simp at hb


/-- A range apart from the stack is apart from the frame. -/
theorem apart_frame (h : AddTermPre rt S σ0 ts t tp cap m0) (hS : 32 ≤ S) {b : BitVec 64} {n : Nat}
    (ho : OffStack m0 S b n) : Apart (rspOf m0 - BitVec.ofNat 64 32) 40 b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts h.2.1
  obtain ⟨hnw, hap⟩ := ho
  unfold Apart at hap ⊢
  rw [toNat_sub_ofNat hS0] at hap
  rw [toNat_sub_ofNat (by omega)]
  omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (h : AddTermPre rt S σ0 ts t tp cap m0) (hS : 32 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts h.2.1
  obtain ⟨⟨hoR, -, -⟩, ⟨hoS, -, -⟩, -, apRS, -, -⟩ := pre_regions h
  obtain ⟨hw0, hw8, hw16, -⟩ := pre_vec h
  have hf : ∀ i < 40, (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 32 + BitVec.ofNat 64 i)).isSome :=
    fun i hi => (stack_ok h.2.1 (frame_stack (fsz := 32) h.2.1 hS
      (by rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]; omega))).1
  refine wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_
  · rw [entry_regions] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · unfold NoWrap; rw [toNat_sub_ofNat (by omega)]; omega
    · exact hoR.1
    · exact hoS.1
  · rw [entry_regions] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hf
    · exact mapped24 hw0 hw8 hw16
    · exact h.2.2.2.2.2.2.1
  · rw [entry_regions]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true]
    exact ⟨⟨apart_frame h hS hoR, apart_frame h hS hoS⟩, apRS, fun _ hf => hf.elim⟩

/-- The runtime at the entry. -/
theorem rtIn0 (h : AddTermPre rt S σ0 ts t tp cap m0) : RtIn rt σ0 m0 (Xb tp cap) σ0 m0 :=
  ⟨h.2.1.2.1, h.2.1.2.2.1, h.2.1.2.2.2.2.1, fun _ ha => .inl ha⟩

/-- **At the entry.** -/
theorem entry_at (h : AddTermPre rt S σ0 ts t tp cap m0) (hS : 32 ≤ S) :
    AtA k m0 σ0 S tp cap entry (fun _ d => d = m0) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (entry_wf h hS) (fun w hw => by cases hw)
    (fun r b n hr i hi => ((entry_regOk (k := k) (d := m0) h hr).facts h.2.1 hS (buf_off h) hi).2) rfl


end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
