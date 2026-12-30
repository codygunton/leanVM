module

public import ProverAsm.Layout.X64.Build.Jobs.Counters.Common
public import ProverX64V3Clmul.Pool.FillEq.Head

/-!
# A task's head of the bytecode counters' trampoline (x86-64)

`task_head`: from a task's head (`L2`, directive `21`) at task `t` below the task count `⌈n / w⌉`,
the machine reaches the chunk's first slot (`L9`, `74`) with the slot's index `w·t` in RDI, the
chunk's first slot's address in R12, its length in bytes in R8, `bytecode_count`'s length in RAX,
the trace in R15 and `gpow`'s `Vec` in RDX (`SlotAt` at slot `0`), memory unchanged.

The run: `wTask` reads the environment's chain (`taskS`'s eight read-only regions), the width is not
zero, the 64- or 32-bit `div` (`step_div`, the environment's variables the quotient and the
remainder of `n` by `w`), then `wT64` or `wT32` (`AfterDiv`), whose leaves but the chunk's first slot
contradict `t < ⌈n / w⌉` (the task at or past the count, or an empty chunk). Each step is within `Rd` and `Wr`
(`Within`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.Counters

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Witness.Closure5Closure3Closure0
open ProverX64V3Clmul.Pool.Fixups (load_eval wordAt_lt)
open ProverX64V3Clmul.Pool.FillEq (cnt_apply shr_or_eq_zero div32_apply div64_apply)
open ProverX64V3Clmul.Pool.GPowers (ult_ofNat)
open ProverAsm.Runtime (WordAt Claim EnvIn walk_thenIn roIn)
open ProverAsm.Contract.Layout LeanVM.Parameters ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

variable [Host] {k : Nat}
variable {m : MachineData} {y : CountersEnv} {w n : Nat} {gpow : Array K} {bc : Array Nat} {S : Nat}
  {De : DataMem} {Rd Wr : BitVec 64 → Prop}

/-- The environment's regions at a task's head: the chain's words and the trace's
`bytecode_count`'s buffer and length. -/
def taskRegions (y : CountersEnv) : List (BitVec 64 × Nat) :=
  [(y.e, 16), (y.v, 24), (y.e0, 8), (y.f, 16), (y.g, 8), (y.h, 8), (y.k, 16),
    (off y.tr 192 + BitVec.ofNat 64 8, 16)]

/-- After the `div`: the walk's leaves but the chunk's first slot contradict `hcGe` and `hcEmpty`;
at the slot, `SlotAt` at slot `0`. -/
theorem after_div (hp : Placed code k) {j : Nat} {S0' S1 S2 S3 S4 S' : SState}
    (hA : AfterDiv j S' S0' S1 S2 S3 S4) {vars : Nat → BitVec 64} {st : MachineData}
    (hwf : (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars).WFRo)
    (hin : EnvIn Rd Wr (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars))
    (hcGe : cGe.eval (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars) = false)
    (hcEmpty : cEmpty.eval (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars) = false)
    {c : Claim} {t : Nat} (h : At m y w n gpow bc De c t (t * w) st)
    (hrax : (Sym.load 8 8 8).eval (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars) =
      BitVec.ofNat 64 bc.size)
    (hrdx : (Sym.load 7 0 8).eval (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars) = y.gp)
    (hrdi : (Sym.bin .mul .W64 (.load 6 0 8) (.reg .rsi)).eval
      (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars) = BitVec.ofNat 64 (t * w))
    (hr8 : lenS.eval (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars) =
      BitVec.ofNat 64 (8 * min w (n - t * w)))
    (hr12 : chunkS.eval (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars) =
      y.base + BitVec.ofNat 64 (8 * (t * w)))
    (hr15 : (Sym.load 7 8 8).eval (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars) = y.tr)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + j))
    (hm : Match (cenv m st (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars) S' s.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 74) ∧
      SlotAt m y w n gpow bc De c t 0 st'.data) s := by
  unfold AfterDiv at hA
  obtain ⟨hw, hrsp4, hrax4, hrdx4, hrdi4, hr84, hr124, hr134, hr154, hr114, hk4, hmem4⟩ := hA
  refine walk_thenIn hp hw hwf hin (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_,
      fun _ ⟨_, hc, _⟩ ↦ ?_, fun s' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  · exact absurd (hc.2.1.symm.trans hcGe) (by decide)
  · exact absurd (hc.2.1.symm.trans hcGe) (by decide)
  · exact absurd (hc.2.1.symm.trans hcEmpty) (by decide)
  · exact absurd (hc.2.1.symm.trans hcEmpty) (by decide)
  have hd : s'.data.dmem = st.dmem := hm'.dmem_eq_ro hwf hmem4
  have hk : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .r14, .rbp], reg s'.data r = reg st r :=
    fun r hr ↦ reg_keep hm' hk4 hr
  refine .done _ ⟨hpc', ⟨⟨leaf_rsp hm' hrsp4, hd ▸ h.frame, hd ▸ h.hiF, by rw [hd, Nat.add_zero]; exact h.out,
      by rw [Nat.add_zero]; exact h.hin, hd ▸ h.kept, hm'.df.trans h.df,
      (hk .rbx (by simp)).trans h.rbx, (hk .r14 (by simp)).trans h.r14, ?_,
      (hk .rcx (by simp)).trans h.rcx, (hk .rsi (by simp)).trans h.rsi,
      (hk .rbp (by simp)).trans h.rbp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine (hm'.regs .r11 _ hr114).trans ?_
    show Env.base _ 1 + BitVec.ofInt 64 0 = y.e
    rw [cenv_base (r := 0) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [Nat.add_zero]; exact (hm'.regs .rdi _ hrdi4).trans hrdi
  · exact (hm'.regs .r12 _ hr124).trans hr12
  · exact (hm'.regs .r13 _ hr134).trans rfl
  · exact (hm'.regs .r8 _ hr84).trans hr8
  · exact (hm'.regs .rax _ hrax4).trans hrax
  · exact (hm'.regs .r15 _ hr154).trans hr15
  · exact (hm'.regs .rdx _ hrdx4).trans hrdx

/-- **A task's head**: at the chunk's first slot. -/
theorem task_head (hp : Placed code k) (hC : Ctx m y w n gpow bc S De) {c : Claim} (hI : Within Rd Wr m y w n gpow bc c)
    {t : Nat}
    (ht : t < (n + w - 1) / w) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 21))
    (h : At m y w n gpow bc De c t (t * w) st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 74) ∧
      SlotAt m y w n gpow bc De c t 0 st'.data) st := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨hcb, hcw, hcn, hcv⟩, hw0, ⟨gcap, -, hgp, -⟩, hks,
    ⟨bcap, hbc0, hbp, hbl, -⟩, hu32, hout⟩ := hC.inv
  -- The read regions.
  have me : (y.e, 16) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 1) rfl
  have me0 : (y.e0, 8) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 2) rfl
  have mf : (y.f, 16) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 3) rfl
  have mg : (y.g, 8) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 4) rfl
  have mh : (y.h, 8) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 5) rfl
  have mk : (y.k, 16) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 6) rfl
  have mv : (y.v, 24) ∈ countersReads y gpow bc := List.mem_of_getElem? (i := 7) rfl
  have mtr : (off y.tr 192, 24) ∈ countersReads y gpow bc := by
    exact List.mem_of_getElem? (i := 10) rfl
  have e16 : off (off y.tr 192) 16 = off y.tr 192 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 := by
    show y.tr + BitVec.ofNat 64 192 + BitVec.ofNat 64 16 =
      y.tr + BitVec.ofNat 64 192 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have hbl' : WordAt m.dmem (off y.tr 192 + BitVec.ofNat 64 16) 8 bc.size := UsizeAt.wordAt hbl
  have hw64 : w < 2 ^ 64 := by have := wordAt_lt hcw; omega
  have hn64 : 8 * n ≤ 2 ^ 64 := by
    have := (inv_out hC.inv).1 y.base (List.mem_singleton_self _)
    unfold NoWrap at this; omega
  have htw : t * w < n := mul_lt_of_lt_tasks hw0 ht
  have ht64 : t < 2 ^ 64 := by
    have : t * 1 ≤ t * w := Nat.mul_le_mul_left t hw0
    omega
  -- The environment.
  let vars : Nat → BitVec 64 := fun j ↦
    if j = 0 then BitVec.ofNat 64 (n / w) else BitVec.ofNat 64 (n % w)
  let env := cenv m st.data (taskRegions y) [1, 2, 3, 4, 5, 6, 7, 8] vars
  have z : ∀ a : BitVec 64, a = a + BitVec.ofNat 64 0 := fun a ↦ (BitVec.add_zero a).symm
  have hwf : env.WFRo := by
    refine cenv_wf h.frame hC.nf ?_ fun r r' h1 hr _ _ _ _ he _ ↦ ?_
    · simp only [taskRegions, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨h.region hC me (z _) (by decide) le_rfl (mapped_cat (x := 8) h1.1 h2.1),
        h.region hC mv (z _) (by decide) le_rfl
          (ProverX64V3Clmul.Pool.GPowers.mapped24 hcb.1 hcw.1 hcn.1),
        h.region hC me0 (z _) (by decide) le_rfl h3.1,
        h.region hC mf (z _) (by decide) le_rfl (mapped_cat (x := 8) h4.1 h5.1),
        h.region hC mg (z _) (by decide) le_rfl h7.1,
        h.region hC mh (z _) (by decide) le_rfl h6.1,
        h.region hC mk (z _) (by decide) le_rfl (mapped_cat (x := 8) h8.1 h9.1),
        h.region hC mtr rfl (by decide) (by decide)
          (mapped_cat (x := 8) (UsizeAt.mapped hbp) (by rw [← e16]; exact (UsizeAt.mapped hbl)))⟩
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [taskRegions] at he
      have := (List.getElem?_eq_some_iff.mp he).1
      simp only [List.length_cons, List.length_nil] at this
      omega
  have hin : EnvIn Rd Wr env := cenv_in hI
    ⟨roIn (by decide) (hI.sub hC me (z _) le_rfl), roIn (by decide) (hI.sub hC mv (z _) le_rfl),
      roIn (by decide) (hI.sub hC me0 (z _) le_rfl), roIn (by decide) (hI.sub hC mf (z _) le_rfl),
      roIn (by decide) (hI.sub hC mg (z _) le_rfl), roIn (by decide) (hI.sub hC mh (z _) le_rfl),
      roIn (by decide) (hI.sub hC mk (z _) le_rfl), roIn (by decide) (hI.sub hC mtr rfl (by simp)), trivial⟩
  have hb : ∀ {r : Nat} {b : BitVec 64} {N : Nat}, (taskRegions y)[r]? = some (b, N) → env.base (r + 1) = b :=
    fun hr ↦ cenv_base hr
  -- The words, the entry's.
  have hbase : ∀ {r : Nat} {b : BitVec 64} {N : Nat} {o : Nat} {x : BitVec 64},
      (taskRegions y)[r]? = some (b, N) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 x.toNat →
      env.load (r + 1) o 8 = x := fun hr hw ↦ load_ptr (by rw [hb hr]; exact hw)
  have hbaseN : ∀ {r : Nat} {b : BitVec 64} {N : Nat} {o v : Nat},
      (taskRegions y)[r]? = some (b, N) → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v →
      env.load (r + 1) o 8 = BitVec.ofNat 64 v := fun hr hw ↦ load_eval (by rw [hb hr]; exact hw)
  have w0 : ∀ {a : BitVec 64} {N v : Nat}, (a, N) ∈ countersReads y gpow bc → 8 ≤ N →
      WordAt m.dmem a 8 v → WordAt st.data.dmem (a + BitVec.ofNat 64 0) 8 v := fun ha hN hw ↦ by
    rw [← z]; exact h.word0 hC ha hN hw
  have le0 : env.load 1 0 8 = y.e0 := hbase (r := 0) rfl (w0 me (by decide) h1)
  have lv : env.load 1 8 8 = y.v := hbase (r := 0) rfl (h.word hC me (o := 8) (by decide) h2)
  have lbase : env.load 2 0 8 = y.base := hbase (r := 1) rfl (w0 mv (by decide) hcb)
  have lw : env.load 2 8 8 = BitVec.ofNat 64 w := hbaseN (r := 1) rfl (h.word hC mv (o := 8) (by decide) hcw)
  have ln : env.load 2 16 8 = BitVec.ofNat 64 n := hbaseN (r := 1) rfl (h.word hC mv (o := 16) (by decide) hcn)
  have lf : env.load 3 0 8 = y.f := hbase (r := 2) rfl (w0 me0 (by decide) h3)
  have lg : env.load 4 0 8 = y.g := hbase (r := 3) rfl (w0 mf (by decide) h4)
  have lh : env.load 4 8 8 = y.h := hbase (r := 3) rfl (h.word hC mf (o := 8) (by decide) h5)
  have lk : env.load 5 0 8 = y.k := hbase (r := 4) rfl (w0 mg (by decide) h7)
  have lw' : env.load 6 0 8 = BitVec.ofNat 64 w := hbaseN (r := 5) rfl (w0 mh (by decide) h6)
  have lgp : env.load 7 0 8 = y.gp := hbase (r := 6) rfl (w0 mk (by decide) h8)
  have ltr : env.load 7 8 8 = y.tr := hbase (r := 6) rfl (h.word hC mk (o := 8) (by decide) h9)
  have lbl : env.load 8 8 8 = BitVec.ofNat 64 bc.size := hbaseN (r := 7) rfl (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.word hC mtr (o := 16) (by decide) hbl')
  have ptr0 : ∀ (r : Nat) (b : BitVec 64) (N : Nat), (taskRegions y)[r]? = some (b, N) →
      ∀ x : BitVec 64, x = b → x = env.base (r + 1) + BitVec.ofInt 64 0 := fun r b N hr x hx ↦ by
    rw [hb hr, hx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hm : Match env taskS st.data := by
    refine match_ofMachine_ro (ro := [1, 2, 3, 4, 5, 6, 7, 8])
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨cenv_rsp h.rsp, ptr0 0 _ _ rfl _ h.r11, trivial⟩ trivial trivial
      ⟨ptr0 1 _ _ rfl _ lv, ptr0 2 _ _ rfl _ le0, ptr0 3 _ _ rfl _ lf, ptr0 4 _ _ rfl _ lg,
        ptr0 5 _ _ rfl _ lh, ptr0 6 _ _ rfl _ lk, ?_, trivial⟩
    show env.load 7 8 8 = env.base 8 + BitVec.ofInt 64 (-200)
    rw [ltr, hb (r := 7) rfl, off, BitVec.add_assoc, BitVec.add_assoc]
    exact (BitVec.add_right_eq_self.mpr (by decide)).symm
  have hcW0 : cW0.eval env = false := by
    simp only [cW0, SBool.eval, Sym.eval, lw, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self]
    rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    omega
  have hcHi : cHi.eval env = decide (n < 2 ^ 32 ∧ w < 2 ^ 32) := by
    simp only [cHi, SBool.eval, Sym.eval, lw, ln]
    exact shr_or_eq_zero (by omega) hw64
  have hrsiE : env.regs .rsi = BitVec.ofNat 64 t := h.rsi
  have hn : nTS.eval env = BitVec.ofNat 64 ((n + w - 1) / w) := by
    simp only [nTS, Sym.eval, SBool.eval]
    exact cnt_apply (by omega) hw0
  have hcGe : cGe.eval env = false := by
    simp only [cGe, SBool.eval, Sym.eval, hn, hrsiE]
    rw [ult_ofNat ht64 (by have := tasks_le (n := n) hw0; omega)]
    simp [ht]
  have hcEmpty : cEmpty.eval env = false := by
    simp only [cEmpty, SBool.eval, Sym.eval, ln, lw, hrsiE, mul_apply', CmpOp.apply, low_W64]
    rw [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; omega), Nat.mul_comm]
    omega
  have hrdi : (Sym.bin .mul .W64 (.load 6 0 8) (.reg .rsi)).eval env = BitVec.ofNat 64 (t * w) := by
    simp only [Sym.eval, lw', hrsiE, mul_apply', Nat.mul_comm]
  have hr14 : env.regs .r14 = -BitVec.ofNat 64 t := h.r14
  have hrbx : env.regs .rbx = BitVec.ofNat 64 (8 * t) := h.rbx
  have hlen : lenS.eval env = BitVec.ofNat 64 (8 * min w (n - t * w)) := by
    simp only [lenS, Sym.eval, SBool.eval, lw, ln, hr14]
    rw [rest_apply (by rw [Nat.mul_comm]; omega), Nat.mul_comm w t, ult_ofNat hw64 (by omega)]
    rw [show (if decide (w < n - t * w) = true then BitVec.ofNat 64 w else BitVec.ofNat 64 (n - t * w)) =
        BitVec.ofNat 64 (min w (n - t * w)) by
      by_cases hlt : w < n - t * w
      · simp only [hlt, decide_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt hlt)]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (by omega : n - t * w ≤ w)]]
    exact shl3_apply _
  have hchunk : chunkS.eval env = y.base + BitVec.ofNat 64 (8 * (t * w)) := by
    simp only [chunkS, Sym.eval, lbase, lw, hrbx, mul_apply']
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    rw [Nat.mul_comm w, Nat.mul_assoc, Nat.mul_comm t w]
  refine walk_thenIn hp wTask_eq hwf hin (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun _ ⟨_, hc0, _⟩ ↦ absurd (hc0.1.symm.trans hcW0) (by decide), fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc1, hpc1⟩ ↦ ?_, trivial⟩
  · -- The 32-bit `div`.
    simp only [CondsOk, AllOf, hcHi, hcW0, and_true, decide_eq_true_eq] at hc1
    obtain ⟨hn32, hw32⟩ := hc1
    obtain ⟨hrax1, hrdx1, hrdi1⟩ := wTask_S1
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hq := div32_apply n w hn32 hw32
    refine Eventually.bindR (step_divAcc (Or.inl rfl) (r := .rdi) (i := 0) (j := 1)
      (infix_at hp div32_at) hm1 (by rw [hm1.regs .rdx _ hrdx1]; rfl) (by
        rw [hm1.regs .rdi _ hrdi1, show (Sym.load 2 8 8).eval env = _ from lw]
        intro h
        have := congrArg BitVec.toNat h
        simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
        change w % 2 ^ 64 % 2 ^ 32 = 0 at this
        omega)
      (by
        rw [hm1.regs .rax _ hrax1, hm1.regs .rdi _ hrdi1]
        show _ = udivW .W32 (UnOp.apply .trunc .W32 ((Sym.load 2 16 8).eval env)) ((Sym.load 2 8 8).eval env)
        rw [show (Sym.load 2 16 8).eval env = env.load 2 16 8 from rfl,
          show (Sym.load 2 8 8).eval env = env.load 2 8 8 from rfl, ln, lw, hq.1]; rfl)
      (by
        rw [hm1.regs .rax _ hrax1, hm1.regs .rdi _ hrdi1]
        show _ = umodW .W32 (UnOp.apply .trunc .W32 ((Sym.load 2 16 8).eval env)) ((Sym.load 2 8 8).eval env)
        rw [show (Sym.load 2 16 8).eval env = env.load 2 16 8 from rfl,
          show (Sym.load 2 8 8).eval env = env.load 2 8 8 from rfl, ln, lw, hq.2]; rfl)) fun s ⟨hps, hms⟩ ↦ ?_
    exact after_div hp wT32_ok hwf hin hcGe hcEmpty h lbl lgp hrdi hlen hchunk ltr hps hms
  · -- The 64-bit `div`.
    obtain ⟨hrax1, hrdx1, hrdi1⟩ := wTask_S2
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hq := div64_apply n w (by omega) hw64
    refine Eventually.bindR (step_divAcc (Or.inr rfl) (r := .rdi) (i := 0) (j := 1)
      (infix_at hp div64_at) hm1 (by rw [hm1.regs .rdx _ hrdx1]; rfl) (by
        rw [hm1.regs .rdi _ hrdi1, show (Sym.load 2 8 8).eval env = _ from lw, low_W64]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        change w % 2 ^ 64 = 0 at this
        omega)
      (by
        rw [hm1.regs .rax _ hrax1, hm1.regs .rdi _ hrdi1]
        show _ = udivW .W64 ((Sym.load 2 16 8).eval env) ((Sym.load 2 8 8).eval env)
        rw [show (Sym.load 2 16 8).eval env = env.load 2 16 8 from rfl,
          show (Sym.load 2 8 8).eval env = env.load 2 8 8 from rfl, ln, lw, hq.1]; rfl)
      (by
        rw [hm1.regs .rax _ hrax1, hm1.regs .rdi _ hrdi1]
        show _ = umodW .W64 ((Sym.load 2 16 8).eval env) ((Sym.load 2 8 8).eval env)
        rw [show (Sym.load 2 16 8).eval env = env.load 2 16 8 from rfl,
          show (Sym.load 2 8 8).eval env = env.load 2 8 8 from rfl, ln, lw, hq.2]; rfl)) fun s ⟨hps, hms⟩ ↦ ?_
    exact after_div hp wT64_ok hwf hin hcGe hcEmpty h lbl lgp hrdi hlen hchunk ltr hps hms

end

end ProverAsm.Layout.X64.Build.Jobs.Counters
