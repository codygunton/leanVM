module

public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Alloc*` hints (x86-64): the shared dispatch

The four `Alloc*` hints (`RHint`'s tags `1`–`4`) enter at `.LBB484_28` (270, `jtTarget 0 t`):
`movl 4(%r14), %r15d` (the hint's `ptr`), `movl 8(%r14), %r13d` (its second field), `decl %eax`,
then the jump through `.LJTI484_1` by `tag - 1`: `AllocFrames` to 278, `Alloc` to 2450,
`AllocDyn` to 517, `AllocArm` to 597 (`jt1_targets`).

`disp_step`: from `HintPre` at 270, the machine at `jtTarget 1 (t - 1)` in `AtDisp`: memory,
RSP, the direction flag, RBX, RBP and R14 as at the entry, R15 and R13 the hint's `u32`s at `4` and
`8`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (RHint)

@[expose] public section

/-- `.LJTI484_1`'s targets, pinned. -/
theorem jt1_targets : jtTarget 1 0 = 278 ∧ jtTarget 1 1 = 2450 ∧ jtTarget 1 2 = 517 ∧
    jtTarget 1 3 = 597 ∧ jtSize 1 = 4 := by decide

/-- The tag, the hint's `u32` at `0`. -/
def tagS : Sym := .load 5 0 4

/-- The table's index: the tag less one, in 32 bits (`decl %eax`). -/
def idxS : Sym := .bin .sub .W32 tagS (.lit 1)

/-- **At the dispatch**: the fixed regions, the hint (region `5`) and `.LJTI484_1` (region `6`,
16 bytes), both read-only; R14 the hint, RBP the `Mem`, RAX the tag, the index below `4`. -/
def dispS : SState :=
  handlerS [40, 16] [5, 6] [(.r14, .ptr 5 0), (.rbp, .ptr 2 0), (.rax, tagS)] [] []
    [(jtLabel 1, 6)] [(idxS, 4)]

/-- The jump's target: `.LJTI484_1` plus its entry at the index. -/
def dispJmp : Sym :=
  .bin .add .W64 (.label (jtLabel 1))
    (.un (.sext .W32) .W64 (.loadx 6 0 (.bin .mul .W64 idxS (.lit 4)) 4))

end

set_option Elab.async false

sym_walk wDisp := run code jt [] 270 dispS

@[expose] public section

/-- **The dispatch's leaf**: the jump by the index, nothing written; R15 and R13 the hint's `u32`s
at `4` and `8`; RBX, RBP, R14 and RSP kept. -/
theorem disp_leaf : wDisp.S0.mem = [] ∧ wDisp.S0.reg .r15 = some (.load 5 4 4) ∧
    wDisp.S0.reg .r13 = some (.load 5 8 4) ∧ wDisp.S0.reg .rbx = some (.reg .rbx) ∧
    wDisp.S0.reg .rbp = some (.ptr 2 0) ∧ wDisp.S0.reg .r14 = some (.ptr 5 0) ∧
    wDisp.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The walk's one leaf, a jump through `dispJmp`. -/
theorem wDisp_eq : run code jt [] 270 dispS = some [⟨[], wDisp.S0, .jmpAt dispJmp⟩] := wDisp

/-- The dispatch's extra regions: the hint, `.LJTI484_1`. -/
def dispEx [Kraken.Labels] (hp : BitVec 64) (i : Nat) : List Region := hintEx hp i ++ [(addrOf (jtLabel 1), 16)]

/-- **Past the dispatch**: at `jtTarget 1 (t - 1)`, memory, RSP, the direction flag, RBX, RBP and
R14 as at `m`; R15 `ptr`, R13 `size`. -/
def AtDisp [Host] (k : Nat) (m : MachineData) (t ptr size : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + jtTarget 1 (t - 1)) ∧ st.data.dmem = m.dmem ∧
    rspOf st.data = rspOf m ∧ st.data.df = m.df ∧ reg st.data .rbx = reg m .rbx ∧
    reg st.data .rbp = reg m .rbp ∧ reg st.data .r14 = reg m .r14 ∧
    reg st.data .r15 = BitVec.ofNat 64 ptr ∧ reg st.data .r13 = BitVec.ofNat 64 size

section
variable [Kraken.Labels] {env : Env}

/-- The index, the tag `t ≥ 1` less one. -/
theorem idx_eval {t : Nat} (h : env.load 5 0 4 = BitVec.ofNat 64 t) (h1 : 1 ≤ t)
    (h32 : t < 2 ^ 32) : idxS.eval env = BitVec.ofNat 64 (t - 1) := by
  show BinOp.apply .sub .W32 (env.load 5 0 4) (BitVec.ofNat 64 1) = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, Width.bits, BitVec.toNat_sub]
  omega

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m : MachineData}

/-- `.LJTI484_1` is read-only data. -/
theorem jt1_mem_roData : (addrOf (jtLabel 1), 16) ∈ roData :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨1, by simp, rfl⟩))

/-- **The dispatch**: from `HintPre` at 270 with an `Alloc*` tag `t` (`1 ≤ t ≤ 4`), the hint's
`u32`s `ptr` at `4` and `size` at `8`, the machine reaches `AtDisp` at `jtTarget 1 (t - 1)`. -/
theorem disp_step (hpl : Placed ExecuteMem.code k) (H : HintPre c s L i n hp sp h sid m)
    (ht1 : 1 ≤ hintTag h) (ht4 : hintTag h ≤ 4) {ptr size : Nat}
    (hptr : WordAt m.dmem (hintAt hp i + 4#64) 4 ptr)
    (hsz : WordAt m.dmem (hintAt hp i + 8#64) 4 size) :
    Eventually (step1 Host.exe) (AtDisp k m (hintTag h) ptr size) ⟨m, Host.addrOf (k + 270)⟩ := by
  set t := hintTag h with htd
  set env := c.env m (dispEx hp i) [5, 6] 0 with henv
  have hr5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hr6 : env.regions[6]? = some (addrOf (jtLabel 1), 16) := rfl
  have hb5 : env.base 5 = hintAt hp i := Env.base_eq hr5
  have hb6 : env.base 6 = addrOf (jtLabel 1) := Env.base_eq hr6
  have hq := H.on.roData_ok (m := m) jt1_mem_roData
  have hwf : env.WFRo := by
    refine H.on.env_wf (fun e he ↦ ?_) (fun e he ↦ ?_) fun j j' e e' _ hro hj hj' ↦ ?_
    · simp only [dispEx, hintEx, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨H.hintMapped, H.hintReads.1⟩
      · exact hq.1
    · simp only [dispEx, hintEx, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact H.hint_apart
      · exact hq.2
    · exfalso
      have h1 := (List.getElem?_eq_some_iff.mp hj).1
      have h2 := (List.getElem?_eq_some_iff.mp hj').1
      simp only [dispEx, hintEx, List.length_append, List.length_singleton] at h1 h2
      rcases hro with hro | hro
      · interval_cases j <;> simp at hro
      · interval_cases j' <;> simp at hro
  have htLt : t < 2 ^ 32 := by omega
  have hTag : env.load 5 0 4 = BitVec.ofNat 64 t := by
    refine load_of_wordAt (o := 0) hb5 ?_
    have := H.hint.2
    rwa [show hintAt hp i + BitVec.ofNat 64 0 = hp + BitVec.ofNat 64 (40 * i) by
      simp [hintAt]]
  have hIdx := idx_eval hTag ht1 htLt
  have hm : Match env dispS m := by
    refine H.on.handler_match (ex := dispEx hp i) (ro := [5, 6]) (ret := 0)
      (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0), (.rax, tagS)]) (ws := []) (al := [])
      (labs := [(jtLabel 1, 6)]) (bd := [(idxS, 4)]) (fun l hl ↦ ?_) (fun q hq ↦ ?_)
      (fun p hp' ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    · simp only [List.mem_singleton] at hl; subst hl; exact hb6
    · simp only [List.mem_singleton] at hq; subst hq
      show (idxS.eval env).toNat < 4
      rw [hIdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact H.r14.trans ((eval_ptr hr5 0).trans (BitVec.add_zero _)).symm
      · exact H.rbp.trans ((eval_ptr (env := env)
          (c.env_base_fixed m (dispEx hp i) [5, 6] 0 (j := 2) rfl) 0).trans
          (BitVec.add_zero _)).symm
      · show reg m .rax = env.load 5 0 4
        rw [hTag]
        apply BitVec.eq_of_toNat_eq
        rw [H.rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- The jump's target.
  obtain ⟨-, -, hent⟩ := H.on.held.jt k hpl 1 (by decide)
  obtain ⟨v, hvw, hvt⟩ := hent (t - 1) (by simp only [jtSize]; omega)
  have hJ : dispJmp.eval env = (Host.addrOf (k + jtTarget 1 (t - 1))).toBitVec := by
    have hmul : (Sym.bin .mul .W64 idxS (.lit 4)).eval env = BitVec.ofNat 64 (4 * (t - 1)) := by
      show BinOp.apply .mul .W64 (idxS.eval env) (BitVec.ofNat 64 4) = _
      rw [hIdx]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact mul4 _
    have hld : env.load 6 (0 + (BitVec.ofNat 64 (4 * (t - 1))).toNat) 4 =
        BitVec.ofNat 64 v.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
      exact load_of_wordAt hb6 hvw
    have hsx : UnOp.apply (.sext .W32) .W64 (BitVec.ofNat 64 v.toNat) = v.signExtend 64 := by
      show ext .W64 ((low .W32 (BitVec.ofNat 64 v.toNat)).signExtend 64) = _
      have : low .W32 (BitVec.ofNat 64 v.toNat) = v := by
        apply BitVec.eq_of_toNat_eq
        simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have := v.isLt
        omega
      rw [this, ext_W64]
    show BinOp.apply .add .W64 (Kraken.Labels.label! (jtLabel 1)).toBitVec
      (UnOp.apply (.sext .W32) .W64
        (env.load 6 (0 + ((Sym.bin .mul .W64 idxS (.lit 4)).eval env).toNat) 4)) = _
    rw [hmul, hld, hsx, ProverX64V3Clmul.Execute.Word.add64_eval]
    exact hvt
  obtain ⟨hmem, h15, h13, hrbx, hrbp, hr14, hrsp⟩ := disp_leaf
  have hpc0 : (⟨m, Host.addrOf (k + 270)⟩ : MachineState).pc = Host.addrOf (k + 270) := rfl
  refine walk_then hpl wDisp_eq hwf ⟨trivial, trivial⟩ hpc0 hm
    ⟨fun st ⟨hm', _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have hr : ∀ r v, wDisp.S0.reg r = some v → reg st.data r = v.eval env := hm'.regs
  refine ⟨?_, hm'.dmem_eq_ro hwf hmem, ?_, hm'.df, hr .rbx _ hrbx, ?_, ?_, ?_, ?_⟩
  · have hpc' : st.pc = Int64.ofBitVec (dispJmp.eval env) := hpc
    rw [hpc', hJ, Int64.ofBitVec_toBitVec]
  · rw [show rspOf st.data = reg st.data .rsp from rfl, hr .rsp _ hrsp, H.on.rsp]
    exact (eval_ptr (c.env_base_fixed _ _ _ _ c.fixedRegs_frame) 8).trans
      (BitVec.sub_add_cancel _ _)
  · rw [hr .rbp _ hrbp, H.rbp]
    have e := eval_ptr (env := env) (c.env_base_fixed m (dispEx hp i) [5, 6] 0 (j := 2) rfl) 0
    simp only [Nat.cast_zero] at e
    rw [e]; simp
  · rw [hr .r14 _ hr14, H.r14]
    have e := eval_ptr (env := env) hr5 0
    simp only [Nat.cast_zero] at e
    rw [e]; simp [hintAt]
  · rw [hr .r15 _ h15]; exact load_of_wordAt (o := 4) hb5 hptr
  · rw [hr .r13 _ h13]; exact load_of_wordAt (o := 8) hb5 hsz

#guard_axioms disp_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc
