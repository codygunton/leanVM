module

public import ProverAsm.Whir.Rec.OpenFirst.RowOnes
import all ProverAsm.Whir.Rec.OpenFirst.RowWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: a row's lanes are copied by the vector loops (x86-64)

`copy_rest`: from 3933, where `J` words are copied, to the end. `copy_four`, `copy_sixteen`: the loops at 3919 and 3894, and then the rest.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mB : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st st' : MachineState} {rp b : BitVec 64} {rc : Nat} {G : Nat → Nat}
  {z n w e j c : Nat} {v : Fin 5 → BitVec 64} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (C : CopyCx ps m0 mB own R rp b rc G z n w e)
include H hAr hS hp C

local notation "At'" => CopyAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mB b G z n e v
local notation "Go" => Eventually (step1 Host.exe)

/-- **The words after the vector loops**: `J` of them are copied, all but the last `n % 4`, or none. -/
theorem copy_rest {J : Nat} (hJ : J < n) (hJ' : J = 0 ∨ J + n % 4 = n) (cont : CopyEnd (fun j m ↦ At' j m) k n (fv m0 mB 128) s0 (Go Z)) (hpc : st.pc = Host.addrOf (k + 3933)) (h : At' J st.data)
    (hcx : reg st.data .rcx = rp + BitVec.ofNat 64 (8 * z)) (hdi : reg st.data .rdi = BitVec.ofNat 64 J) (hdx : reg st.data .rdx = BitVec.ofNat 64 (8 * J)) (hr : Reaches s0 st) : Go Z st := by
  obtain ⟨z1, z2, z3⟩ := C.sizes
  let rs : List (BitVec 64) := [b, rp + BitVec.ofNat 64 (8 * z), v 0, v 1, v 2, v 3, v 4, BitVec.ofNat 64 e, 0, BitVec.ofNat 64 J, BitVec.ofNat 64 (8 * J)]
  have hA : Mid8At m0 [] u33 (mg m0 mB [] rs []) := rfl
  let E := u33.envAt k (mg m0 mB [] rs []) st.data
  have g1368 : (NativeRustcX64.Sym.var (1000 + 368)).eval E = BitVec.ofNat 64 n := gfv.trans (by rw [C.f368])
  have q4 := left4_eval (E := E) (x := .var 27) (y := .var (1000 + 368)) rfl g1368 hJ z2
  have q3 : (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var (1000 + 368))) (.lit 3)) (.lit 0)).eval E = decide (n % 4 = 0) := by
    rw [← byte3 n (by omega), ← g1368]
    rfl
  have next : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds E k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S [] = true → lf.S.reg .r14 = some (.reg .r14) →
      (lf.S.reg .rax = some (.var 18) ∧ lf.S.reg .r10 = some (.var 20) ∧ lf.S.reg .r11 = some (.var 21) ∧ lf.S.reg .r13 = some (.var 22) ∧ lf.S.reg .rbp = some (.var 23) ∧ lf.S.reg .rbx = some (.var 24) ∧
        lf.S.reg .r12 = some (.var 25)) → At' J st'.data := fun {lf st'} hl hsp hw h14 hg ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr h.mid hS hA extra_nil .nil C.held hl hsp (by omega) hw rfl trivial h14
    exact ⟨hm, leaf_reg hl hg.1, leaf_reg hl hg.2.1, leaf_reg hl hg.2.2.1, leaf_reg hl hg.2.2.2.1, leaf_reg hl hg.2.2.2.2.1, leaf_reg hl hg.2.2.2.2.2.1, leaf_reg hl hg.2.2.2.2.2.2, h.out.same fun i hi ↦
      hsame _ (h.mid.kept.own_stk H C.bN.1 (inRange_lt (by show i < 8 * n; omega))) fun _ hx ↦ absurd hx List.not_mem_nil, h.le⟩
  refine mid_walk8 H hAr h.mid hS hp y33 hA extra_nil .nil hpc (us := [368, 672, 2608, 16, 528, 128]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨h.rax, hcx, h.r10, h.r11, h.r13, h.rbp, h.rbx, h.r12, hdi, hdx, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl _ ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · have h4 := isT q4 hl.2.1.1
    have h3 := isT q3 hl.2.1.2.1
    omega
  · have h4 := isF q4 hl.2.1.1
    have h3 := isT q3 hl.2.1.2.1
    obtain rfl : J = 0 := by omega
    exact copy_tail H hAr hS hp C cont (n / 4) 0 (by omega) (by omega) st' hl.2.2 (next hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) ((leaf_reg hl rfl).trans (C.tail_ptr (x := .var 25) (E := E) rfl gfv gfv))
      ((leaf_reg hl rfl).trans (C.tail_idx (x := .var 27) (E := E) rfl gfv (Nat.zero_le n))) (leaf_reg hl (v := .var 28) rfl) hr'
  · have h3 := isF q3 hl.2.1.1
    exact copy_ones H hAr hS hp C hJ hJ' cont (n % 4) J rfl (by omega) st' hl.2.2 (next hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (leaf_reg hl (v := .var 19) rfl) (leaf_reg hl (v := .var 27) rfl)
      (leaf_reg hl (v := .var 28) rfl) (leaf_reg hl (v := .var 27) rfl) ((leaf_reg hl (v := .var (1000 + 672)) rfl).trans (gfv.trans (by rw [C.f672]))) hr'

/-- **Four words a turn**, up to the last multiple of four. -/
theorem copy_four (cont : CopyEnd (fun j m ↦ At' j m) k n (fv m0 mB 128) s0 (Go Z)) :
    ∀ (c j : Nat), j + 4 * c = n / 4 * 4 → 0 < c → ∀ st, st.pc = Host.addrOf (k + 3919) → At' j st.data → reg st.data .rcx = rp + BitVec.ofNat 64 (8 * z) → reg st.data .rsi = BitVec.ofNat 64 j →
      reg st.data .rdx = BitVec.ofNat 64 (n / 4 * 4) → Reaches s0 st → Go Z st := by
  obtain ⟨z1, z2, z3⟩ := C.sizes
  intro c
  induction c with
  | zero => exact fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
  | succ c ih =>
  intro j hj _ st hpc h hcx hsi hdx hr
  have hjn : j + 4 ≤ n := by omega
  obtain ⟨hE, hO⟩ := copy_extra H C h (c := 4) hjn (by decide)
  let es := copyEs rp b z j 4
  let rs : List (BitVec 64) := [b, rp + BitVec.ofNat 64 (8 * z), v 0, v 1, v 2, v 3, v 4, BitVec.ofNat 64 e, 0, BitVec.ofNat 64 j, BitVec.ofNat 64 (n / 4 * 4)]
  have hA : Mid8At m0 es u19 (mg m0 mB es rs []) := rfl
  let E := u19.envAt k (mg m0 mB es rs []) st.data
  have b1 : E.base 1 = rp + BitVec.ofNat 64 (8 * (z + j)) := base8' (i := 0) hA rfl
  have b2 : E.base 2 = b + BitVec.ofNat 64 (8 * j) := base8' (i := 1) hA rfl
  have g1368 : (NativeRustcX64.Sym.var (1000 + 368)).eval E = BitVec.ofNat 64 n := gfv.trans (by rw [C.f368])
  have q : (SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.lit 4) (.var 27))).eval E = decide (n / 4 * 4 = 4 + j) := nv_eq (x := n / 4 * 4) rfl (nv_add (a := .lit 4) (b := .var 27) (x := 4) (y := j) rfl rfl) (by omega) (by omega)
  have q' : (SBool.cmp .eq .W64 (.var (1000 + 368)) (.var 28)).eval E = decide (n = n / 4 * 4) := nv_eq g1368 (y := n / 4 * 4) rfl (by omega) (by omega)
  have w0 : ∀ i < 4, hasWord u19 y19.S0 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have w1 : ∀ i < 4, hasWord u19 y19.S1 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have w2 : ∀ i < 4, hasWord u19 y19.S2 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have g2032 : (NativeRustcX64.Sym.var (1000 + 2032)).eval E = BitVec.ofNat 64 (8 * (n / 4 * 4)) := gfv.trans (by rw [C.f2032])
  refine mid_walk8 H hAr h.mid hS hp y19 hA hE hO hpc (us := [368, 2032, 128]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨h.rax, hcx, h.r10, h.r11, h.r13, h.rbp, h.rbx, h.r12, hsi, hdx, trivial⟩ trivial ⟨?_, ?_, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · refine (pv_add (a := .var 19) (E := E) (i := 8 * z) rfl (nv_mul (a := .var 27) (x := j) (E := E) rfl 8) (n := 8 * (z + j)) (by omega)).trans ?_
    show _ = E.base 1 + 0#64
    rw [b1, BitVec.add_zero]
  · refine (pv_add (a := .var 18) (E := E) (i := 0) (p0 b) (nv_mul (a := .var 27) (x := j) (E := E) rfl 8) (n := 8 * j) (by omega)).trans ?_
    show _ = E.base 2 + 0#64
    rw [b2, BitVec.add_zero]
  · have hc := isT (nv_not q) hl.2.1.1
    exact ih (j + 4) (by omega) (by omega) st' hl.2.2 (copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl w0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (leaf_reg hl (v := .var 19) rfl)
      ((leaf_reg hl rfl).trans ((nv_add (a := .lit 4) (b := .var 27) (E := E) (x := 4) (y := j) rfl rfl).trans (by rw [Nat.add_comm]))) (leaf_reg hl (v := .var 28) rfl) hr'
  · have hn := isT (nv_not q') hl.2.1.1
    have hc := not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have h1 := copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl w1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [show j + 4 = n / 4 * 4 by omega] at h1
    exact copy_rest H hAr hS hp C (by omega) (.inr (by omega)) cont hl.2.2 h1 (leaf_reg hl (v := .var 19) rfl) (leaf_reg hl (v := .var 28) rfl) ((leaf_reg hl rfl).trans g2032) hr'
  · have hn := not_not.mp (isF (nv_not q') hl.2.1.1)
    have hc := not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have h1 := copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl w2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [show j + 4 = n by omega] at h1
    rw [← hn] at g2032
    exact cont st' hl.2.2 h1 ((leaf_reg hl rfl).trans g2032) ((leaf_reg hl (v := .var (1000 + 128)) rfl).trans gfv) hr'

/-- **Sixteen words a turn**, up to the last multiple of sixteen. -/
theorem copy_sixteen (cont : CopyEnd (fun j m ↦ At' j m) k n (fv m0 mB 128) s0 (Go Z)) :
    ∀ (c j : Nat), j + 16 * c = n / 16 * 16 → 0 < c → ∀ st, st.pc = Host.addrOf (k + 3894) → At' j st.data → reg st.data .rcx = rp + BitVec.ofNat 64 (8 * z) → reg st.data .rdx = rp + BitVec.ofNat 64 (8 * z + 96) →
      reg st.data .rsi = BitVec.ofNat 64 j → reg st.data .rdi = BitVec.ofNat 64 (n / 16 * 16) → Reaches s0 st → Go Z st := by
  obtain ⟨z1, z2, z3⟩ := C.sizes
  intro c
  induction c with
  | zero => exact fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
  | succ c ih =>
  intro j hj _ st hpc h hcx hdx hsi hdi hr
  have hjn : j + 16 ≤ n := by omega
  obtain ⟨hE, hO⟩ := copy_extra H C h (c := 16) hjn (by decide)
  let es := copyEs rp b z j 16
  let rs : List (BitVec 64) := [b, rp + BitVec.ofNat 64 (8 * z), v 0, v 1, v 2, v 3, v 4, BitVec.ofNat 64 e, rp + BitVec.ofNat 64 (8 * z + 96), BitVec.ofNat 64 j, BitVec.ofNat 64 (n / 16 * 16)]
  have hA : Mid8At m0 es u94 (mg m0 mB es rs []) := rfl
  let E := u94.envAt k (mg m0 mB es rs []) st.data
  have b1 : E.base 1 = rp + BitVec.ofNat 64 (8 * (z + j)) := base8' (i := 0) hA rfl
  have b2 : E.base 2 = b + BitVec.ofNat 64 (8 * j) := base8' (i := 1) hA rfl
  have g1368 : (NativeRustcX64.Sym.var (1000 + 368)).eval E = BitVec.ofNat 64 n := gfv.trans (by rw [C.f368])
  have q : (SBool.cmp .eq .W64 (.var 28) (.bin .add .W64 (.lit 16) (.var 27))).eval E = decide (n / 16 * 16 = 16 + j) := nv_eq (x := n / 16 * 16) rfl (nv_add (a := .lit 16) (b := .var 27) (x := 16) (y := j) rfl rfl) (by omega) (by omega)
  have q' : (SBool.cmp .eq .W64 (.var (1000 + 368)) (.var 28)).eval E = decide (n = n / 16 * 16) := nv_eq g1368 (y := n / 16 * 16) rfl (by omega) (by omega)
  have q3 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var (1000 + 368)) (.lit 12)) (.lit 0)).eval E = decide (n % 16 < 4) := by
    rw [← byte12 n (by omega), ← g1368]
    rfl
  have w0 : ∀ i < 16, hasWord u94 y94.S0 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have w1 : ∀ i < 16, hasWord u94 y94.S1 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have w2 : ∀ i < 16, hasWord u94 y94.S2 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have w3 : ∀ i < 16, hasWord u94 y94.S3 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have g2024 : (NativeRustcX64.Sym.var (1000 + 2024)).eval E = BitVec.ofNat 64 (8 * (n / 16 * 16)) := gfv.trans (by rw [C.f2024])
  refine mid_walk8 H hAr h.mid hS hp y94 hA hE hO hpc (us := [368, 2024, 128, 2600]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨h.rax, hcx, h.r10, h.r11, h.r13, h.rbp, h.rbx, h.r12, hdx, hsi, hdi, trivial⟩ trivial ⟨?_, ?_, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial, trivial⟩ hr
    ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · refine (pv_add (a := .var 26) (E := E) (i := 8 * z + 96) rfl (nv_mul (a := .var 27) (x := j) (E := E) rfl 8) (n := 8 * (z + j) + 96) (by omega)).trans ?_
    show _ = E.base 1 + 96#64
    rw [b1, BitVec.ofNat_add, BitVec.add_assoc]
  · refine (pv_add (a := .var 18) (E := E) (i := 0) (p0 b) (nv_mul (a := .var 27) (x := j) (E := E) rfl 8) (n := 8 * j) (by omega)).trans ?_
    show _ = E.base 2 + 0#64
    rw [b2, BitVec.add_zero]
  · have hc := isT (nv_not q) hl.2.1.1
    exact ih (j + 16) (by omega) (by omega) st' hl.2.2 (copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl w0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (leaf_reg hl (v := .var 19) rfl) (leaf_reg hl (v := .var 26) rfl)
      ((leaf_reg hl rfl).trans ((nv_add (a := .lit 16) (b := .var 27) (E := E) (x := 16) (y := j) rfl rfl).trans (by rw [Nat.add_comm]))) (leaf_reg hl (v := .var 28) rfl) hr'
  · have h12 := isT q3 hl.2.1.1
    have hn := isT (nv_not q') hl.2.1.2.1
    have hc := not_not.mp (isF (nv_not q) hl.2.1.2.2.1)
    have h1 := copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl w1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [show j + 16 = n / 16 * 16 by omega] at h1
    exact copy_rest H hAr hS hp C (by omega) (.inr (by omega)) cont hl.2.2 h1 (leaf_reg hl (v := .var 19) rfl) (leaf_reg hl (v := .var 28) rfl) ((leaf_reg hl rfl).trans g2024) hr'
  · have h12 := isF q3 hl.2.1.1
    have hc := not_not.mp (isF (nv_not q) hl.2.1.2.2.1)
    have h1 := copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl w2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [show j + 16 = n / 16 * 16 by omega] at h1
    exact copy_four H hAr hS hp C cont (n / 4 - n / 16 * 4) (n / 16 * 16) (by omega) (by omega) st' hl.2.2 h1 (leaf_reg hl (v := .var 19) rfl) (leaf_reg hl (v := .var 28) rfl)
      ((leaf_reg hl (v := .var (1000 + 2600)) rfl).trans (gfv.trans (by rw [C.f2600]))) hr'
  · have hn := not_not.mp (isF (nv_not q') hl.2.1.1)
    have hc := not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have h1 := copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl w3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [show j + 16 = n by omega] at h1
    rw [← hn] at g2024
    exact cont st' hl.2.2 h1 ((leaf_reg hl rfl).trans g2024) ((leaf_reg hl (v := .var (1000 + 128)) rfl).trans gfv) hr'

end

end

end ProverAsm.Whir.Rec.OpenFirst
