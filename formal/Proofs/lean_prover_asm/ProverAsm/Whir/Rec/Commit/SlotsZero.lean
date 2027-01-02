module

public import ProverAsm.Whir.Rec.Commit.SlotsBlock
import all ProverAsm.Whir.Rec.Commit.Walks5
import all ProverAsm.Whir.Rec.Commit.Walks6
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level's next commitment: the slots are set to zero

- `block_leaf`: a walk that writes a part of one held block.
- `zero_four`, `zero_one`: the two loops, four slots a turn and one slot a turn.
- `slots_zero` (2896 to 2935): the first word of each slot is zero: no value.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

set_option linter.unusedSectionVars false

public section

theorem and_four {n : Nat} (hn : n < 2 ^ 57) : BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 144115188075855868) = BitVec.ofNat 64 (4 * (n / 4)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nat64 (by omega), nat64 (by omega), nat64 (by omega)]
  have d : (n &&& 144115188075855868) / 4 = n / 4 := by
    rw [show 4 = 2 ^ 2 from rfl, Nat.and_div_two_pow, show 144115188075855868 / 2 ^ 2 = 2 ^ 55 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have m : (n &&& 144115188075855868) % 4 = 0 := by
    rw [show 4 = 2 ^ 2 from rfl, Nat.and_mod_two_pow, show 144115188075855868 % 2 ^ 2 = 0 from rfl, Nat.and_zero]
  omega

theorem rem_four (n : Nat) : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (n % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 3 % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shl_rem : ∀ r < 4, BinOp.apply .shl .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * r) := by decide

theorem sub_neg (n : Nat) : BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551488) = BitVec.ofNat 64 (n + 128) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 18446744073709551488 = -128#64 from by decide, BitVec.sub_neg]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 st' : MachineState} {buf : BitVec 64} {L : List (Nat × Nat)} {A : Cut2} {g : Nat → BitVec 64} {B : Nat}

theorem block_extra (H : Home rt S σ T pool wp tb cell sc blocks ps m0) {f : Nat} {own' : List (BitVec 64 × Nat)} {m : MachineData} (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own' m) (hb : (buf, B) ∈ own') {o n : Nat} (h0 : 0 < n)
    (hn : o + n ≤ B) : Extra S m0 m [(off buf o, n)] := by
  obtain ⟨hm, hw, -⟩ := hk.la.2.2 _ (hk.own.live _ hb)
  have hw : buf.toNat + B ≤ 2 ^ 64 := hw
  have e : (off buf o).toNat = buf.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ q, InRange (off buf o) n q → InRange buf B q := fun q hq ↦ by
    rw [inRange_iff (by rw [e]; omega), e] at hq
    exact (inRange_iff hw).mpr (by omega)
  refine ⟨fun r hr ↦ ?_, fun r hr q hq ↦ ?_, List.pairwise_singleton _ _⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨fun i hi ↦ mapped_in hm (hin _ (inRange_lt' hi)), by unfold NoWrap; rw [e]; omega, h0⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact hk.own_stk H hb (hin q hq)

/-- **A walk that writes the bytes `a` to `b` of a part of the held block `buf`**, and no byte of the frame: the other blocks' bytes stay, and so do the words of this block outside that range. -/
theorem block_leaf (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S)
    (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own recFrame σ' lines' ((buf, B) :: own) L st.data) (hnew : (buf, B) ∉ own) {o n a b : Nat} (h0 : 0 < n) (hn : o + n ≤ B)
    (hA : WideAt m0 recFrame [(off buf o, n)] A g) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 8)) (hw : writesWithin lf.S [(1, a, b)] = true) (hb : b ≤ n) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own recFrame σ' lines' ((buf, B) :: own) L st'.data ∧ FrSame m0 recFrame frN [] st.data.dmem st'.data.dmem ∧ ∀ i, i + 8 ≤ B → i + 8 ≤ o + a ∨ o + b ≤ i → Eqs st.data.dmem st'.data.dmem (off buf i) 8 := by
  have hk := h.kept
  have hm0 : (buf, B) ∈ (buf, B) :: own := List.mem_cons_self
  obtain ⟨-, hwr, -⟩ := hk.la.2.2 _ (hk.own.live _ hm0)
  have hwr : buf.toNat + B ≤ 2 ^ 64 := hwr
  have hE := block_extra H hk hm0 h0 hn
  have e : (off buf o).toNat = buf.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ q, InRange (off buf o) n q → InRange buf B q := fun q hq ↦ by
    rw [inRange_iff (by rw [e]; omega), e] at hq
    exact (inRange_iff hwr).mpr (by omega)
  obtain ⟨h1, h2, h3⟩ := wide_leaf (f' := recFrame) (o := 8) H hAr hk (by decide) hS hA hE hl hsp (by omega) hw fun p hp ↦ .inr ⟨0, _, by rw [List.mem_singleton.mp hp], rfl, by rw [List.mem_singleton.mp hp]; exact hb,
    fun q hq ↦ .inr ⟨_, hm0, hin q hq⟩⟩
  have hoff : ∀ q, ¬ scratchRet m0 S q → ¬ (buf.toNat + o + a ≤ q.toNat ∧ q.toNat < buf.toNat + o + b) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hx ↦ h3 q hq fun p hp i r hi hr ↦ by
    rw [List.mem_singleton.mp hp] at hi ⊢
    obtain rfl : i = 0 := by have : (1 : Nat) = i + 1 := hi; omega
    cases hr
    rw [e]
    exact hx
  have h2 : FrSame m0 recFrame frN [] st.data.dmem st'.data.dmem := h2
  refine ⟨⟨⟨h1, ?_, h.same.trans fun b' hb' q hq ↦ hoff q (hk.own_stk H (List.mem_cons_of_mem _ hb') hq) fun hx ↦ ?_, h.sub⟩, fun q hq ↦ (hoff q (ps_stk H hq) fun hx ↦ ?_).trans (h.state q hq)⟩, h2, fun i hi hx j hj ↦ ?_⟩
  · have := h.frame.trans h2
    rwa [List.append_nil] at this
  · have hq' : InRange buf B q := (inRange_iff hwr).mpr (by omega)
    have := live_eq hk.la (hk.own.live b' (List.mem_cons_of_mem _ hb')) (hk.own.live _ hm0) hq hq'
    exact hnew (this ▸ hb')
  · exact hk.own_ps H hm0 ((inRange_iff hwr).mpr (by omega)) hq
  · have e' : (off buf i + BitVec.ofNat 64 j).toNat = buf.toNat + i + j := by
      unfold off
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    refine hoff _ (hk.own_stk H hm0 ((inRange_iff hwr).mpr (by rw [e']; omega))) ?_
    rw [e']
    omega

/-- **The first `j` slots are empty**, in the two loops: the block is held beside the blocks `own`. -/
structure ZeroAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (d1 : DataMem)
    (own : List (BitVec 64 × Nat)) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (buf : BitVec 64) (n size : Nat) (L : List (Nat × Nat)) (j : Nat) (st : MachineState) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own recFrame σ' lines' ((buf, 128 * n) :: own) L st.data
  regs : SlotRegs m0 n size buf st.data
  done : ∀ i < j, WordAt st.data.dmem (off buf (128 * i)) 8 0

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) {n size : Nat} (hnew : (buf, 128 * n) ∉ own)
include H hAr hS hp hnew

omit H hAr hS hp hnew in
/-- One turn's slots join the empty ones. -/
theorem zero_turn {st' : MachineState} {j j' : Nat} (h : ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L j st) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own recFrame σ' lines' ((buf, 128 * n) :: own) L st'.data)
    (hd : FrSame m0 recFrame frN [] st.data.dmem st'.data.dmem) (r12 : reg st'.data .r12 = reg st.data .r12) (r14 : reg st'.data .r14 = reg st.data .r14)
    (r15 : reg st'.data .r15 = reg st.data .r15) (hold : ∀ i < j, Eqs st.data.dmem st'.data.dmem (off buf (128 * i)) 8) (hnw : ∀ i, j ≤ i → i < j' → WordAt st'.data.dmem (off buf (128 * i)) 8 0) :
    ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L j' st' :=
  ⟨hM, h.regs.keep hd rfl r12 r14 r15, fun i hi ↦ if h' : i < j then (hold i h').wordAt (h.done i h') else hnw i (Nat.not_lt.mp h') hi⟩

/-- **The loop over four slots.** -/
theorem zero_four (hn : n < 2 ^ 56) {R : MachineState → Prop}
    (cont : ∀ st', ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L (4 * (n / 4)) st' → reg st'.data .rax = BitVec.ofNat 64 (n % 4) → reg st'.data .rcx = BitVec.ofNat 64 (4 * (n / 4)) →
      st'.pc = Host.addrOf (k + 2935) ∧ n % 4 = 0 ∨ st'.pc = Host.addrOf (k + 2925) ∧ n % 4 ≠ 0 → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (r i : Nat) (st : MachineState), i + r = n / 4 → 0 < r → ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L (4 * i) st → reg st.data .rax = BitVec.ofNat 64 (n % 4) →
      reg st.data .rcx = BitVec.ofNat 64 (4 * i) → reg st.data .rdx = BitVec.ofNat 64 (4 * (n / 4)) → reg st.data .rsi = off buf (512 * i) + BitVec.ofNat 64 384 → st.pc = Host.addrOf (k + 2914) → Reaches s0 st →
      Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero => intro _ _ _ h0; omega
  | succ r ih =>
    intro i st hir _ h rax rcx rdx rsi hpc hr
    have hE := block_extra H h.mid.kept List.mem_cons_self (o := 512 * i) (n := 512) (by decide) (by omega)
    have hA : WideAt m0 recFrame [(off buf (512 * i), 512)] atY4 (gB m0 0 0 0 n buf (off buf (512 * i)) (BitVec.ofNat 64 (n % 4)) (BitVec.ofNat 64 (4 * i)) (BitVec.ofNat 64 (4 * (n / 4))) 0) := rfl
    have eb : ∀ (o : Nat), (Sym.ptr 1 (o : Int)).eval (atY4.envAt k (gB m0 0 0 0 n buf (off buf (512 * i)) (BitVec.ofNat 64 (n % 4)) (BitVec.ofNat 64 (4 * i)) (BitVec.ofNat 64 (4 * (n / 4))) 0) st.data) = off buf (512 * i) + BitVec.ofNat 64 o := fun o ↦ by
      show (atY4.envAt _ _ _).base 1 + BitVec.ofInt 64 (o : Int) = _
      rw [wide_base' hA (i := 0) rfl, BitVec.ofInt_natCast]
    have step : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (atY4.envAt k (gB m0 0 0 0 n buf (off buf (512 * i)) (BitVec.ofNat 64 (n % 4)) (BitVec.ofNat 64 (4 * i)) (BitVec.ofNat 64 (4 * (n / 4))) 0) st.data) k st' →
        lf.S.reg .rsp = some (.ptr 0 8) → writesWithin lf.S [(1, 0, 392)] = true → lf.S.reg .r12 = some (.reg .r12) → lf.S.reg .r14 = some (.reg .r14) → lf.S.reg .r15 = some (.reg .r15) →
        (([0, 1, 2, 3] : List Nat).all fun o ↦ hasWord atY4 lf.S 1 (128 * o) (.lit 0)) = true → ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L (4 * (i + 1)) st' := by
      intro lf st' hl f1 f2 f3 f4 f5 f6
      obtain ⟨hM, hf, hold⟩ := block_leaf H hAr hS h.mid hnew (by decide) (by omega) hA hl f1 f2 (by decide)
      refine zero_turn h hM hf (hl.1.regs _ _ f3) (hl.1.regs _ _ f4) (hl.1.regs _ _ f5) (fun i' hi' ↦ hold _ (by omega) (by omega)) fun i' h1 h2 ↦ ?_
      have := wide_word hA hl (List.all_eq_true.mp f6 (i' - 4 * i) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) rfl
      unfold off at this ⊢
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 512 * i + 128 * (i' - 4 * i) = 128 * i' by omega] at this
    have ecx : BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * i)) = BitVec.ofNat 64 (4 * (i + 1)) := by rw [ProverAsm.Commit.X64.Keep.add_nat]; congr 1; omega
    have cnt : ∀ b, (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (4 * (n / 4))) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * i)))) = b → b = !decide (r = 0) := fun b h ↦ by
      rw [ecx, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)] at h
      rw [← h]
      congr 2
      exact propext (by omega)
    have cra : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (n % 4)) (BitVec.ofNat 64 (n % 4))) (BitVec.ofNat 64 0) = b → b = decide (n % 4 = 0) := fun b h ↦ by
      rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 (n % 4)) (BitVec.ofNat 64 (n % 4)) = BitVec.ofNat 64 (n % 4) by simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self], ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
      exact h.symm
    refine wide_walk H h.mid.kept hS hp wY4 hA hE hpc ?_ (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp ↦ absurd hp List.not_mem_nil) (fun p hp ↦ absurd hp List.not_mem_nil) (fun p hp ↦ absurd hp List.not_mem_nil)
      (fun p hp ↦ absurd hp List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    · intro p hp'
      simp only [atY4, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl
      · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, wide_ptr hA 0]
        exact h.mid.kept.rsp.trans (by unfold slot; simp)
      · exact rax
      · exact rcx
      · exact rdx
      · exact rsi.trans (eb 384).symm
    · have h0 : r ≠ 0 := by have := cnt true hl.2.1.1; simpa using this
      refine ih (i + 1) st' (by omega) (by omega) (step hl rfl (by decide) rfl rfl rfl (by decide +kernel)) (hl.1.regs .rax _ rfl) ((hl.1.regs .rcx _ rfl).trans ecx) (hl.1.regs .rdx _ rfl) ?_ hl.2.2 hr'
      refine ((hl.1.regs .rsi _ rfl).trans (eb 896)).trans ?_
      unfold off
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
    all_goals
      have h0 : r = 0 := by have := cnt false hl.2.1.2.1; simpa using this
      have hz := step hl rfl (by decide) rfl rfl rfl (by decide +kernel)
      rw [show 4 * (i + 1) = 4 * (n / 4) by omega] at hz ecx
      refine cont st' hz (hl.1.regs .rax _ rfl) ((hl.1.regs .rcx _ rfl).trans ecx) ?_ hr'
    · exact .inl ⟨hl.2.2, of_decide_eq_true (cra true hl.2.1.1).symm⟩
    · exact .inr ⟨hl.2.2, of_decide_eq_false (cra false hl.2.1.1).symm⟩

/-- **The loop over one slot**, from slot `j` to slot `n`. -/
theorem zero_one (hn : n < 2 ^ 56) {j : Nat} {R : MachineState → Prop}
    (cont : ∀ st', ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L n st' → st'.pc = Host.addrOf (k + 2935) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (r i : Nat) (st : MachineState), j + i + r = n → 0 < r → ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L (j + i) st → reg st.data .rax = BitVec.ofNat 64 (128 * (n - j)) →
      reg st.data .rcx = off buf (128 * j) → reg st.data .rdx = BitVec.ofNat 64 (128 * i) → st.pc = Host.addrOf (k + 2930) → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero => intro _ _ _ h0; omega
  | succ r ih =>
    intro i st hir _ h rax rcx rdx hpc hr
    have hE := block_extra H h.mid.kept List.mem_cons_self (o := 128 * (j + i)) (n := 8) (by decide) (by omega)
    have hA : WideAt m0 recFrame [(off buf (128 * (j + i)), 8)] atY (gB m0 0 0 0 n buf (off buf (128 * (j + i))) (BitVec.ofNat 64 (128 * (n - j))) (off buf (128 * j)) 0 (BitVec.ofNat 64 (128 * i))) := rfl
    have step : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (atY.envAt k (gB m0 0 0 0 n buf (off buf (128 * (j + i))) (BitVec.ofNat 64 (128 * (n - j))) (off buf (128 * j)) 0 (BitVec.ofNat 64 (128 * i))) st.data) k st' →
        lf.S.reg .rsp = some (.ptr 0 8) → writesWithin lf.S [(1, 0, 8)] = true → lf.S.reg .r12 = some (.reg .r12) → lf.S.reg .r14 = some (.reg .r14) → lf.S.reg .r15 = some (.reg .r15) →
        hasWord atY lf.S 1 0 (.lit 0) = true → ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L (j + (i + 1)) st' := by
      intro lf st' hl f1 f2 f3 f4 f5 f6
      obtain ⟨hM, hf, hold⟩ := block_leaf H hAr hS h.mid hnew (by decide) (by omega) hA hl f1 f2 (by decide)
      refine zero_turn h hM hf (hl.1.regs _ _ f3) (hl.1.regs _ _ f4) (hl.1.regs _ _ f5) (fun i' hi' ↦ hold _ (by omega) (by omega)) fun i' h1 h2 ↦ ?_
      have := wide_word hA hl f6 rfl
      rwa [show (off buf (128 * (j + i)), 8).1 + BitVec.ofNat 64 0 = off buf (128 * i') by rw [show i' = j + i by omega]; exact BitVec.add_zero _] at this
    have edx : BinOp.apply .sub .W64 (BitVec.ofNat 64 (128 * i)) (BitVec.ofNat 64 18446744073709551488) = BitVec.ofNat 64 (128 * (i + 1)) := by rw [sub_neg]; congr 1
    have cnt : ∀ b, (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 (128 * (n - j))) (BinOp.apply .sub .W64 (BitVec.ofNat 64 (128 * i)) (BitVec.ofNat 64 18446744073709551488))) = b → b = !decide (r = 0) := fun b h ↦ by
      rw [edx, ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by omega)] at h
      rw [← h]
      congr 2
      exact propext (by omega)
    refine wide_walk H h.mid.kept hS hp wY hA hE hpc ?_ (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp ↦ absurd hp List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp ↦ absurd hp List.not_mem_nil)
      (fun p hp ↦ absurd hp List.not_mem_nil) ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    · intro p hp'
      simp only [atY, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, wide_ptr hA 0]
        exact h.mid.kept.rsp.trans (by unfold slot; simp)
      · exact rax
      · exact rcx
      · exact rdx
    · obtain rfl := List.mem_singleton.mp hp'
      show BinOp.apply .add .W64 (off buf (128 * j)) (BitVec.ofNat 64 (128 * i)) = (atY.envAt _ _ _).base 1 + BitVec.ofInt 64 ((0 : Nat) : Int)
      rw [wide_base' hA (i := 0) rfl, BitVec.ofInt_natCast]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold off
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
    · have h0 : r ≠ 0 := by have := cnt true hl.2.1.1; simpa using this
      exact ih (i + 1) st' (by omega) (by omega) (step hl rfl (by decide) rfl rfl rfl (by decide +kernel)) (hl.1.regs .rax _ rfl) (hl.1.regs .rcx _ rfl) ((hl.1.regs .rdx _ rfl).trans edx) hl.2.2 hr'
    · have h0 : r = 0 := by have := cnt false hl.2.1.1; simpa using this
      have hz := step hl rfl (by decide) rfl rfl rfl (by decide +kernel)
      rw [show j + (i + 1) = n by omega] at hz
      exact cont st' hz hl.2.2 hr'

/-- **From 2896 to 2935: the slots are empty.** -/
theorem slots_zero (hn : n < 2 ^ 56) (h0 : 0 < n) (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own recFrame σ' lines' ((buf, 128 * n) :: own) L st.data) (hg : SlotRegs m0 n size buf st.data)
    (hT : ∃ perf eff, n = perf + eff ∧ reg st.data .r13 = BitVec.ofNat 64 perf ∧ reg st.data .rbp = BitVec.ofNat 64 eff) (hpc : st.pc = Host.addrOf (k + 2896)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L n st' → st'.pc = Host.addrOf (k + 2935) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨perf, eff, hpe, r13, rbp⟩ := hT
  -- From the tail's start: the slots that the first loop did not do.
  have tail : ∀ {st : MachineState}, ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L (4 * (n / 4)) st → reg st.data .rax = BitVec.ofNat 64 (n % 4) → reg st.data .rcx = BitVec.ofNat 64 (4 * (n / 4)) →
      st.pc = Host.addrOf (k + 2925) → n % 4 ≠ 0 → Reaches s0 st → Eventually (step1 Host.exe) R st := fun {st} hz rax rcx hpc h4 hr ↦ by
    refine walk0 (g := gB m0 0 0 0 n buf 0 (BitVec.ofNat 64 (n % 4)) (BitVec.ofNat 64 (4 * (n / 4))) 0 0) H hAr hS hp hz.mid.kept wZ1 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
    · intro p hp'
      simp only [atZ1, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rax)
      · exact .inr (.inr rcx)
    · intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨rfl, rfl, by decide, hz.regs.w16⟩
    obtain ⟨hM, -, rg, -⟩ := leaf0 H hAr hS hz.mid.kept rfl rfl hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide) (by decide)
    have hM' := hz.mid.trans hM
    rw [show L ++ frOf [] = L from List.append_nil L] at hM'
    have hold : ∀ i < 4 * (n / 4), Eqs st.data.dmem st'.data.dmem (off buf (128 * i)) 8 := fun i hi ↦ (Eqs.ofOwn hM.same (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)).sub (by omega)
    refine zero_one H hAr hS hp hnew hn cont (n % 4) 0 st' (j := 4 * (n / 4)) (by omega) (by omega) (zero_turn hz hM' hM.frame (rg .r12 rfl) (rg .r14 rfl) (rg .r15 rfl) hold fun i h1 h2 ↦ by omega) ?_ ?_ (rg .rdx rfl) hl.2.2 hr'
    · refine ((rg .rax rfl).trans (shl_rem _ (by omega))).trans ?_
      congr 2
      omega
    · refine (rg .rcx rfl).trans ?_
      show BinOp.apply .add .W64 buf (BinOp.apply .shl .W64 (BitVec.ofNat 64 (4 * (n / 4))) (BitVec.ofNat 64 7)) = _
      rw [shl_seven (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
  have h0' : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = b → b = false := fun b h ↦ by
    rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = BitVec.ofNat 64 n by simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self], ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
    rw [← h]
    exact decide_eq_false (by omega)
  have c3 : ∀ b, (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BinOp.apply .add .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 18446744073709551615))) (BitVec.ofNat 64 3)) = b → b = !decide (n < 4) := fun b h ↦ by
    rw [ProverAsm.Commit.X64.Keep.add_nat, ProverAsm.Commit.X64.Keep.add_nat, show BitVec.ofNat 64 (eff + (perf + 18446744073709551615)) = BitVec.ofNat 64 (n - 1) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega, ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide)] at h
    rw [← h]
    congr 2
    exact propext (by omega)
  refine walk0 (g := gB m0 0 perf eff n buf 0 0 0 0 0) H hAr hS hp h.kept wO2 rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨trivial, trivial, trivial, trivial⟩ hr
    ⟨fun _ hl _ ↦ absurd (h0' _ hl.2.1.1) (by decide), fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atO2, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r13)
    · exact .inr (.inr rbp)
    · exact .inr (.inr hg.r15)
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨rfl, rfl, by decide, hg.w16⟩
  all_goals
    obtain ⟨hM, -, rg, -⟩ := leaf0 H hAr hS h.kept rfl rfl hl (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide) (by decide)
    have hM' := h.trans hM
    rw [show L ++ frOf [] = L from List.append_nil L] at hM'
    have hz : ZeroAt rt S σ T pool wp tb cell sc blocks ps m0 d1 own σ' lines' buf n size L (4 * 0) st' :=
      ⟨hM', hg.keep hM.frame rfl (rg .r12 rfl) (rg .r14 rfl) ((rg .r15 rfl).trans hg.r15.symm), fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    have rax := (rg .rax rfl).trans (rem_four n)
  · have h4 : ¬ n < 4 := by have := c3 true hl.2.1.1; simpa using this
    refine zero_four H hAr hS hp hnew hn (fun st2 hz2 a1 a2 a3 hr2 ↦ ?_) (n / 4) 0 st' (by omega) (by omega) hz rax (rg .rcx rfl) ((rg .rdx rfl).trans (and_four (by omega))) ?_ hl.2.2 hr'
    · rcases a3 with ⟨a3, a4⟩ | ⟨a3, a4⟩
      · rw [show 4 * (n / 4) = n by omega] at hz2
        exact cont st2 hz2 a3 hr2
      · exact tail hz2 a1 a2 a3 a4 hr2
    · refine (rg .rsi rfl).trans ?_
      show BinOp.apply .add .W64 buf (BitVec.ofNat 64 384) = off buf (512 * 0) + _
      simp only [BinOp.apply, low_W64, ext_W64, off]
      rw [show BitVec.ofNat 64 (512 * 0) = 0#64 from rfl, BitVec.add_zero]
  · have h4 : n < 4 := by have := c3 false hl.2.1.1; simpa using this
    refine tail (by rwa [show n / 4 = 0 by omega]) rax ?_ hl.2.2 (by omega) hr'
    rw [show n / 4 = 0 by omega]
    exact rg .rcx rfl

end

#guard_axioms slots_zero

end

end ProverAsm.Whir.Rec.Commit
