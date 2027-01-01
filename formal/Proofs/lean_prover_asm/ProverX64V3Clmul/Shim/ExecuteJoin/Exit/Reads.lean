import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Vector
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: all the reads copied (x86-64)

- `CopyAt.zx`: four reads in a vector register;
- `Now.copy16`, `Now.copy4`: the loops that copy 16 reads and four reads at a time (402 to 414, 424 to 430);
- `Now.reads`: all the reads (297 to 352).
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Blk Within within_add and_self_eq0 loadW apart_of_off)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)
open Kraken.X64

theorem vat_ok [Kraken.Labels] {m : MachineData} {rs : List Blk} (r : RegMm) : VecOk (Env.ofMachine m rs (fun _ ↦ 0) 0) (vat r).2 (m.zmms.get512 r) := fun j hj ↦ by
  have hj8 : j < 8 := by
    have : 64 * j < 512 := hj
    omega
  rw [vat, vlaneAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj8]
  rfl

section
variable [Host] {c : Call} {σ σ1 : RtState} {m m1 m' : MachineData} {all : List Blk} {k : Nat} {st : MachineState} {R : MachineState → Prop} {ub : BitVec 64} {nr ucap T j : Nat} {w : Nat → Nat}

omit [Host] in
theorem ReadsIn.lt (W : ReadsIn c m1.dmem all ub nr ucap T w) {x : Nat} (h : x < nr) : w (T + x) < 2 ^ 64 := by
  rw [W.val x h]
  exact lt_of_lt_of_le (wordOf_lt_pow _ _ 4) (by norm_num)

/-- The address of a load of four reads. -/
abbrev zxAddr (idx : Reg64) (sc : Width) (o : Int64) : AddrExpr := { base := some (.reg .r14), idx := some { reg := idx, scale := sc }, disp := .int64 o }

/-- **Four reads in a vector register**, from read `j + b`. -/
theorem CopyAt.zx (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) (W : ReadsIn c m1.dmem all ub nr ucap T w) {i : Nat} {r : RegMm} {idx : Reg64} {sc : Width} {o : Int64} (hc : ec[i]? = some (zxOp r idx sc o)) {x : Sym} (hx : s0.addr (zxAddr idx sc o) = some x)
    (I : CopyAt c σ1 m1 all ub nr T w σ j st.data) {b : Nat} (hb : j + b + 4 ≤ nr) (hev : x.eval (En c st.data []) = ub + BitVec.ofNat 64 (4 * (j + b))) (hpc : st.pc = Host.addrOf (k + i))
    (cont : ∀ st', st'.pc = Host.addrOf (k + (i + 1)) → st'.data.regs = st.data.regs → CopyAt c σ1 m1 all ub nr T w σ j st'.data → (∀ r', r ≠ r' → st'.data.zmms.get512 r' = st.data.zmms.get512 r') →
      (∀ t < 4, lane64 (st'.data.zmms.get512 r) t = BitVec.ofNat 64 (w (T + j + (b + t)))) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfit := W.fit
  have hle := W.le
  have hB := W.mem (by omega)
  have hnw := (S.pt.rt.2.1.2.2 _ (S.live _ hB)).2.1
  have hw : Within (ub + BitVec.ofNat 64 (4 * (j + b))) 16 ub (4 * ucap) := within_add hnw (by omega) (by decide)
  have ha := I.now.blkArea S hB List.not_mem_nil hw (by decide)
  refine Eventually.bind (zx_step hp hc hpc (fun p ↦ (I.now.start0.addr hx p).trans hev) ha.mapped) fun st' ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ?_
  refine cont st' h1 h2 (I.keep hfit (by omega) (I.now.same (by unfold rspOf; rw [h2]) h3 h4) (fun q _ ↦ by rw [h3]) fun r _ ↦ by rw [h2]) h5 fun t ht ↦ ?_
  rw [h6 t ht, Nat.add_assoc T, W.val (j + (b + t)) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (j + b) + 4 * t = 4 * (j + (b + t)) by omega]
  congr 1
  exact I.now.blkWord S hB List.not_mem_nil (within_add hnw (by omega) (by decide))

theorem src16 (rest : List Blk) (h14 : m.regs.get64 .r14 = ub) (h8 : m.regs.get64 .r8 = BitVec.ofNat 64 (2 * j)) : (Sym.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r8) (.lit 2))).eval (En c m rest) = ub + BitVec.ofNat 64 (4 * (j + 0)) := by
  show BinOp.apply .add .W64 (m.regs.get64 .r14) (BinOp.apply .mul .W64 (m.regs.get64 .r8) (BitVec.ofNat 64 2)) = _
  rw [h14, h8, mul64, add64]
  congr 2
  omega

theorem src16o (rest : List Blk) (h14 : m.regs.get64 .r14 = ub) (h8 : m.regs.get64 .r8 = BitVec.ofNat 64 (2 * j)) (b : Nat) :
    (Sym.bin .add .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r8) (.lit 2))) (.lit (4 * b))).eval (En c m rest) = ub + BitVec.ofNat 64 (4 * (j + b)) := by
  show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r8) (.lit 2))).eval (En c m rest)) (BitVec.ofNat 64 (4 * b)) = _
  rw [src16 rest h14 h8, add64, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-- The register with the reads `4 a` to `4 a + 3` of a block of 16. -/
def vr (a : Nat) : RegMm := [RegMm.mm0, .mm1, .mm2, .mm3].getD a .mm0

/-- **16 reads at a time** (402 to 414), from read `j` to read `M`. -/
theorem Now.copy16 (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) (W : ReadsIn c m1.dmem all ub nr ucap T w) {M : Nat} (hM : M ≤ nr) (s : Nat) : ∀ (j : Nat) (st : MachineState), j + 16 * (s + 1) = M → CopyAt c σ1 m1 all ub nr T w σ j st.data → st.pc = Host.addrOf (k + 402) →
    st.data.regs.get64 .rdi = c.buf + BitVec.ofNat 64 (8 * T) + BitVec.ofNat 64 96 → st.data.regs.get64 .r8 = BitVec.ofNat 64 (2 * j) → st.data.regs.get64 .rsi = BitVec.ofNat 64 (2 * M) →
    (∀ st', st'.pc = Host.addrOf (k + 414) → CopyAt c σ1 m1 all ub nr T w σ M st'.data → (∀ r ∈ vRegs, st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  have hfit := W.fit
  induction s with
  | zero => ?_
  | succ s ih => ?_
  all_goals
    intro j st hj I hpc hdi h8 hsi cont
    refine I.now.runW S hp v402 rfl (by decide) noWrites (I.now.wf0 S) I.now.start0 hpc fun st0 S0 x ⟨e', hk0⟩ N0 hs0 hm0 hpc0 ↦ ?_
    subst e'
    have hks0 := keepB_reg hk0 I.now.start0 hm0
    have I0 := I.keep hfit (by omega) N0 (noWrite_same hs0) fun r hr ↦ hks0 r (by simp only [copyRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
    have h80 : st0.data.regs.get64 .r8 = BitVec.ofNat 64 (2 * j) := (hks0 .r8 (by simp)).trans h8
    refine I0.zx S hp W zxOps.1 (x := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r8) (.lit 2))) (by decide +kernel) (b := 0) (by omega) (src16 _ I0.r14 h80) hpc0 fun sa pa ga Ia oa la ↦ ?_
    refine Ia.zx S hp W zxOps.2.1 (x := .bin .add .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r8) (.lit 2))) (.lit (4 * 4))) (by decide +kernel) (b := 4) (by omega) (src16o _ Ia.r14 (by rw [ga]; exact h80) 4) pa fun sb pb gb Ib ob lb ↦ ?_
    refine Ib.zx S hp W zxOps.2.2.1 (x := .bin .add .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r8) (.lit 2))) (.lit (4 * 8))) (by decide +kernel) (b := 8) (by omega) (src16o _ Ib.r14 (by rw [gb, ga]; exact h80) 8) pb fun sc pc gc Ic oc lc ↦ ?_
    refine Ic.zx S hp W zxOps.2.2.2.1 (x := .bin .add .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r8) (.lit 2))) (.lit (4 * 12))) (by decide +kernel) (b := 12) (by omega) (src16o _ Ic.r14 (by rw [gc, gb, ga]; exact h80) 12) pc fun sd pd gd Id od ld ↦ ?_
    have hg : ∀ r, sd.data.regs.get64 r = st0.data.regs.get64 r := fun r ↦ by rw [gd, gc, gb, ga]
    have hlane : ∀ a < 4, ∀ t < 4, lane64 (sd.data.zmms.get512 (vr a)) t = BitVec.ofNat 64 (w (T + j + (4 * a + t))) := fun a ha t ht ↦ by
      match a, ha with
      | 0, _ => exact (by show lane64 (sd.data.zmms.get512 .mm0) t = _; rw [od _ (by decide), oc _ (by decide), ob _ (by decide)]; exact la t ht)
      | 1, _ => exact (by show lane64 (sd.data.zmms.get512 .mm1) t = _; rw [od _ (by decide), oc _ (by decide)]; exact lb t ht)
      | 2, _ => exact (by show lane64 (sd.data.zmms.get512 .mm2) t = _; rw [od _ (by decide)]; exact lc t ht)
      | 3, _ => exact ld t ht
    -- The stores.
    have hW := Id.now.win S (a := T + j) (b := 16) (by omega) (by decide)
    have hwf : (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 128)]).WF := Id.now.pt.wf hc (fun _ hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hW) (List.pairwise_singleton _ _)
    have hal : dst16.eval (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 128)]) = c.buf + BitVec.ofNat 64 (8 * (T + j)) + BitVec.ofNat 64 96 := by
      show BinOp.apply .add .W64 (sd.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (sd.data.regs.get64 .r8) (BitVec.ofNat 64 4)) = _
      rw [hg, hg, h80, hks0 .rdi (by simp), hdi, mul64, add64, ← dst_addr T j, show 2 * j * 4 = 8 * j by omega]
      ac_rfl
    have hm1 : Match (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 128)]) (init [976, 128] [(.rsp, .ptr 0 0)] [] [] [(dst16, 1, 96)]) sd.data :=
      Id.now.start (rest := [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 128)]) (sz := [128]) (kr := []) (al := [(dst16, 1, 96)]) rfl trivial ⟨hal, trivial⟩
    have hm : Match (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 128)]) sV16 sd.data := { hm1 with
      vregs := fun r ls h ↦ by
        have e : ls = (vat r).2 := by cases r <;> first | (cases h; rfl) | cases h
        rw [e]
        exact vat_ok r }
    refine Id.now.runW S hp v407 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) hwf hm pd fun st1 S' x ⟨e', hmem, h8', hk⟩ N1 hs1 hm1 hpc1 ↦ ?_
    · rw [List.mem_singleton] at hp
      subst hp
      cases hb
      exact .inr (.inr (win_bw hc (a := T + j) (b := 16) (by omega) (by decide) h1 h2).1)
    subst e'
    have hks := keepB_reg hk hm hm1
    have hfw : ∀ a < 4, ∀ t < 4, ∀ b < 8, findWrite 1 (8 * (4 * a + t) + b) S'.mem = some (.vreg (vr a) t, b) := by rw [hmem]; decide
    have I1 : CopyAt c σ1 m1 all ub nr T w σ (j + 16) st1.data := by
      refine Id.write hc hfit (b := 16) (by omega) (by decide) N1 (r := 1) rfl hs1 (fun r hr ↦ hks r (by simp only [copyRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) fun i hi ↦ ?_
      have hit : i = 4 * (i / 4) + i % 4 := by omega
      rw [hit]
      refine (word_written hm1 (r := 1) (o := 8 * (4 * (i / 4) + i % 4)) (b := c.buf + BitVec.ofNat 64 (8 * (T + j))) rfl (by omega) (hfw (i / 4) (by omega) (i % 4) (by omega))).trans ?_
      show (lane64 (sd.data.zmms.get512 (vr (i / 4))) (i % 4)).toNat = _
      rw [hlane _ (by omega) _ (by omega), toNat_ofNat64]
      rw [Nat.add_assoc]
      exact W.lt (by omega)
    have hinc : BinOp.apply .add .W64 (BitVec.ofNat 64 32) (sd.data.regs.get64 .r8) = BitVec.ofNat 64 (2 * (j + 16)) := by
      rw [hg, h80, add64n]
      congr 1
      omega
    have h81 : st1.data.regs.get64 .r8 = BitVec.ofNat 64 (2 * (j + 16)) := (hm1.regs _ _ h8').trans hinc
    have hkr : ∀ r ∈ Reg64.rdi :: .rsi :: vRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (hks r hr).trans ((hg r).trans (hks0 r (by simp only [vRegs, copyRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)))
    have hcond : (SBool.not (.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.lit 32) (.reg .r8)))).eval (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 128)]) = !decide (M = j + 16) := by
      show (!CmpOp.apply .eq .W64 (sd.data.regs.get64 .rsi) (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (sd.data.regs.get64 .r8))) = _
      rw [hg .rsi, hks0 .rsi (by simp), hsi, hinc, eq64]
      congr 1
      exact decide_eq_decide.mpr ((ofNat64_inj (by omega) (by omega)).trans (by omega))
  · simp only [PcOk, hcond, show M = j + 16 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact cont st1 hpc1 (show M = j + 16 by omega ▸ I1) fun r hr ↦ hkr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  · simp only [PcOk, hcond, show ¬ M = j + 16 by omega, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    exact ih (j + 16) st1 (by omega) I1 (hpc1.trans (ec_label hp cLabels.2.2.2.2.2.2.2.1)) ((hkr .rdi (by simp)).trans hdi) h81 ((hkr .rsi (by simp)).trans hsi) fun st' h1 h2 h3 ↦
      cont st' h1 h2 fun r hr ↦ (h3 r hr).trans (hkr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))

/-- **Four reads at a time** (424 to 430), from read `j` to read `M`. -/
theorem Now.copy4 (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) (W : ReadsIn c m1.dmem all ub nr ucap T w) {M : Nat} (hM : M ≤ nr) (s : Nat) : ∀ (j : Nat) (st : MachineState), j + 4 * (s + 1) = M → CopyAt c σ1 m1 all ub nr T w σ j st.data → st.pc = Host.addrOf (k + 424) →
    st.data.regs.get64 .rax = c.buf + BitVec.ofNat 64 (8 * T) → st.data.regs.get64 .rsi = BitVec.ofNat 64 j → st.data.regs.get64 .rcx = BitVec.ofNat 64 M →
    (∀ st', st'.pc = Host.addrOf (k + 430) → CopyAt c σ1 m1 all ub nr T w σ M st'.data → (∀ r ∈ Reg64.rcx :: .rax :: copyRegs, st'.data.regs.get64 r = st.data.regs.get64 r) → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  have hfit := W.fit
  induction s with
  | zero => ?_
  | succ s ih => ?_
  all_goals
    intro j st hj I hpc hax hsi hcx cont
    refine I.now.runW S hp v424 rfl (by decide) noWrites (I.now.wf0 S) I.now.start0 hpc fun st0 S0 x ⟨e', hk0⟩ N0 hs0 hm0 hpc0 ↦ ?_
    subst e'
    have hks0 := keepB_reg hk0 I.now.start0 hm0
    have I0 := I.keep hfit (by omega) N0 (noWrite_same hs0) fun r hr ↦ hks0 r (by simp only [copyRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
    have hsi0 : st0.data.regs.get64 .rsi = BitVec.ofNat 64 j := (hks0 .rsi (by simp)).trans hsi
    refine I0.zx S hp W zxOps.2.2.2.2 (x := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .rsi) (.lit 4))) (by decide +kernel) (b := 0) (by omega) ?_ hpc0 fun sd pd gd Id _ ld ↦ ?_
    · show BinOp.apply .add .W64 (st0.data.regs.get64 .r14) (BinOp.apply .mul .W64 (st0.data.regs.get64 .rsi) (BitVec.ofNat 64 4)) = _
      rw [I0.r14, hsi0, mul64, add64, Nat.mul_comm, Nat.add_zero]
    have hg : ∀ r, sd.data.regs.get64 r = st0.data.regs.get64 r := fun r ↦ by rw [gd]
    have hW := Id.now.win S (a := T + j) (b := 4) (by omega) (by decide)
    have hwf : (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]).WF := Id.now.pt.wf hc (fun _ hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hW) (List.pairwise_singleton _ _)
    have hal : dst4.eval (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]) = c.buf + BitVec.ofNat 64 (8 * (T + j)) := by
      show BinOp.apply .add .W64 (sd.data.regs.get64 .rax) (BinOp.apply .mul .W64 (sd.data.regs.get64 .rsi) (BitVec.ofNat 64 8)) = _
      rw [hg, hg, hsi0, hks0 .rax (by simp), hax, mul64, add64, ← dst_addr T j, Nat.mul_comm j]
    have hm1 : Match (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]) (init [976, 32] [(.rsp, .ptr 0 0)] [] [] [(dst4, 1, 0)]) sd.data :=
      Id.now.start (rest := [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]) (sz := [32]) (kr := []) (al := [(dst4, 1, 0)]) rfl trivial ⟨hal.trans (BitVec.add_zero _).symm, trivial⟩
    have hm : Match (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]) sV4 sd.data := { hm1 with
      vregs := fun r ls h ↦ by
        have e : ls = (vat r).2 := by cases r <;> first | (cases h; rfl) | cases h
        rw [e]
        exact vat_ok r }
    refine Id.now.runW S hp v426 rfl (by decide) (fun p hp b sz hb q h1 h2 ↦ ?_) hwf hm pd fun st1 S' x ⟨e', hmem, hsi', hk⟩ N1 hs1 hm1 hpc1 ↦ ?_
    · rw [List.mem_singleton] at hp
      subst hp
      cases hb
      exact .inr (.inr (win_bw hc (a := T + j) (b := 4) (by omega) (by decide) h1 h2).1)
    subst e'
    have hks := keepB_reg hk hm hm1
    have hfw : ∀ t < 4, ∀ b < 8, findWrite 1 (8 * t + b) S'.mem = some (.vreg .mm0 t, b) := by rw [hmem]; decide
    have I1 : CopyAt c σ1 m1 all ub nr T w σ (j + 4) st1.data := by
      refine Id.write hc hfit (b := 4) (by omega) (by decide) N1 (r := 1) rfl hs1 (fun r hr ↦ hks r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) fun i hi ↦ ?_
      refine (word_written hm1 (r := 1) (o := 8 * i) (b := c.buf + BitVec.ofNat 64 (8 * (T + j))) rfl (by omega) (hfw i hi)).trans ?_
      show (lane64 (sd.data.zmms.get512 .mm0) i).toNat = _
      rw [ld i hi, toNat_ofNat64, Nat.zero_add]
      rw [Nat.add_assoc]
      exact W.lt (by omega)
    have hinc : BinOp.apply .add .W64 (BitVec.ofNat 64 4) (sd.data.regs.get64 .rsi) = BitVec.ofNat 64 (j + 4) := by rw [hg, hsi0, add64n, Nat.add_comm]
    have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (j + 4) := (hm1.regs _ _ hsi').trans hinc
    have hkr : ∀ r ∈ Reg64.rcx :: .rax :: copyRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (hks r hr).trans ((hg r).trans (hks0 r (List.mem_cons_of_mem _ hr)))
    have hcond : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 4) (.reg .rsi)))).eval (En c sd.data [(c.buf + BitVec.ofNat 64 (8 * (T + j)), 32)]) = !decide (M = j + 4) := by
      show (!CmpOp.apply .eq .W64 (sd.data.regs.get64 .rcx) (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (sd.data.regs.get64 .rsi))) = _
      rw [hg .rcx, hks0 .rcx (by simp), hcx, hinc, eq64]
      congr 1
      exact decide_eq_decide.mpr (ofNat64_inj (by omega) (by omega))
  · simp only [PcOk, hcond, show M = j + 4 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact cont st1 hpc1 (show M = j + 4 by omega ▸ I1) hkr
  · simp only [PcOk, hcond, show ¬ M = j + 4 by omega, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    exact ih (j + 4) st1 (by omega) I1 (hpc1.trans (ec_label hp cLabels.2.2.2.2.2.2.2.2.2)) ((hkr .rax (by simp)).trans hax) hsi1 ((hkr .rcx (by simp)).trans hcx) fun st' h1 h2 h3 ↦ cont st' h1 h2 fun r hr ↦ (h3 r hr).trans (hkr r hr)

/-! ## All the reads -/

omit [Host] in
theorem low8_12 {n : Nat} (h : n % 16 < 4) : n % 256 &&& 12 = 0 := by
  have key : ∀ a < 256, a % 16 < 4 → a &&& 12 = 0 := by decide +kernel
  exact key (n % 256) (Nat.mod_lt _ (by decide)) (by omega)

/-- **The four-read loop and what is left** (418 to 352), from read `j`. -/
theorem Now.copyRest (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) (W : ReadsIn c m1.dmem all ub nr ucap T w) (hj : j % 4 = 0) (hj4 : j + 4 ≤ nr) (I : CopyAt c σ1 m1 all ub nr T w σ j st.data) (hpc : st.pc = Host.addrOf (k + 418))
    (hax : st.data.regs.get64 .rax = c.buf + BitVec.ofNat 64 (8 * T)) (hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 j) (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 2305843009213693936)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 352) → CopyAt c σ1 m1 all ub nr T w σ nr st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  have hfit := W.fit
  refine I.now.runW S hp v418 rfl (by decide) noWrites (I.now.wf0 S) I.now.start0 hpc fun st1 S' x ⟨e', hsi, hcx', hk⟩ N1 hs1 hm1 hpc1 ↦ ?_
  subst e'
  have hks := keepB_reg hk I.now.start0 hm1
  have I1 := I.keep hfit (by omega) N1 (noWrite_same hs1) fun r hr ↦ hks r (List.mem_cons_of_mem _ hr)
  have hM : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (4 * (nr / 4)) := by
    rw [hm1.regs _ _ hcx']
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 12) (st.data.regs.get64 .rdx)) (st.data.regs.get64 .r9) = _
    rw [hdx, I.r9, add64n, and64 _ _ (by norm_num) (by omega), Nat.and_comm]
    have h := andHi (n := nr) (s := 2) (t := 59) (by norm_num; omega)
    norm_num at h
    rw [show 12 + 2305843009213693936 = 2305843009213693948 by norm_num, h]
  refine Now.copy4 S hp W (M := 4 * (nr / 4)) (by omega) ((4 * (nr / 4) - j) / 4 - 1) j st1 (by omega) I1 hpc1 ((hks .rax (by simp)).trans hax) ((hm1.regs _ _ hsi).trans hcx) hM fun st2 hpc2 I2 hk2 ↦ ?_
  have hcx2 := (hk2 .rcx (by simp)).trans hM
  have hax2 := (hk2 .rax (by simp)).trans ((hks .rax (by simp)).trans hax)
  refine I2.now.runW S hp v430 rfl (by decide) noWrites (I2.now.wf0 S) I2.now.start0 hpc2 fun st3 S3 x ⟨e', hk3⟩ N3 hs3 hm3 hpc3 ↦ ?_
  subst e'
  have hks3 := keepB_reg hk3 I2.now.start0 hm3
  have I3 := I2.keep hfit (by omega) N3 (noWrite_same hs3) fun r hr ↦ hks3 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have hcond : (SBool.cmp .eq .W64 (.reg .r9) (.reg .rcx)).eval (En c st2.data []) = decide (nr = 4 * (nr / 4)) := by
    show CmpOp.apply .eq .W64 (st2.data.regs.get64 .r9) (st2.data.regs.get64 .rcx) = _
    rw [I2.r9, hcx2, eq64]
    exact decide_eq_decide.mpr (ofNat64_inj (by omega) (by omega))
  simp only [PcOk, hcond] at hpc3
  by_cases h0 : nr = 4 * (nr / 4)
  · rw [decide_eq_true h0, ite_eq_left rfl] at hpc3
    rw [← h0] at I3
    exact cont st3 (hpc3.trans (ec_label hp vLabels.2.2.2)) I3
  · rw [decide_eq_false h0, ite_eq_right (by decide)] at hpc3
    refine N3.runW S hp v432 rfl (by decide) noWrites (N3.wf0 S) N3.start0 hpc3 fun st4 S4 x ⟨e', hk4⟩ N4 hs4 hm4 hpc4 ↦ ?_
    subst e'
    have hks4 := keepB_reg hk4 N3.start0 hm4
    have I4 := I3.keep hfit (by omega) N4 (noWrite_same hs4) fun r hr ↦ hks4 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    exact Now.copyTail S hp W (by omega) (by omega) I4 (hpc4.trans (ec_label hp cLabels.2.1)) ((hks4 .rax (by simp)).trans ((hks3 .rax (by simp)).trans hax2)) ((hks4 .rcx (by simp)).trans ((hks3 .rcx (by simp)).trans hcx2)) cont

/-- **The vector copy** (387 to 352), of four reads or more. -/
theorem Now.copyVec (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) (W : ReadsIn c m1.dmem all ub nr ucap T w) (h4 : 4 ≤ nr) (I : CopyAt c σ1 m1 all ub nr T w σ 0 st.data) (hpc : st.pc = Host.addrOf (k + 387)) (hax : st.data.regs.get64 .rax = c.buf + BitVec.ofNat 64 (8 * T))
    (cont : ∀ st', st'.pc = Host.addrOf (k + 352) → CopyAt c σ1 m1 all ub nr T w σ nr st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  have hfit := W.fit
  refine I.now.runW S hp v387 rfl (by decide) noWrites (I.now.wf0 S) I.now.start0 hpc fun st1 S' x ⟨e', hdx, hk⟩ N1 hs1 hm1 hpc1 ↦ ?_
  subst e'
  have hks := keepB_reg hk I.now.start0 hm1
  have I1 := I.keep hfit (by omega) N1 (noWrite_same hs1) fun r hr ↦ hks r (List.mem_cons_of_mem _ hr)
  have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 2305843009213693936 := hm1.regs _ _ hdx
  have hax1 := (hks .rax (by simp)).trans hax
  have hcond : (SBool.not (.cmp .ult .W64 (.reg .r9) (.lit 16))).eval (En c st.data []) = decide (16 ≤ nr) := by
    show (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 16)) = _
    rw [I.r9, ult64, toNat_ofNat64 (by omega), toNat_ofNat64 (by decide), ← decide_not]
    exact decide_eq_decide.mpr (by omega)
  simp only [PcOk, hcond] at hpc1
  by_cases h16 : 16 ≤ nr
  · simp only [h16, decide_true, ↓reduceIte] at hpc1
    refine N1.runW S hp v393 rfl (by decide) noWrites (N1.wf0 S) N1.start0 (hpc1.trans (ec_label hp cLabels.2.2.2.2.2.2.1)) fun st2 S2 x ⟨e', hcx, hsi, hdi, h8, hk2⟩ N2 hs2 hm2 hpc2 ↦ ?_
    subst e'
    have hks2 := keepB_reg hk2 N1.start0 hm2
    have I2 := I1.keep hfit (by omega) N2 (noWrite_same hs2) fun r hr ↦ hks2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    have hcx2 : st2.data.regs.get64 .rcx = BitVec.ofNat 64 (16 * (nr / 16)) := by
      rw [hm2.regs _ _ hcx]
      show BinOp.apply .and .W64 (st1.data.regs.get64 .r9) (st1.data.regs.get64 .rdx) = _
      rw [hdx1, I1.r9, and64 _ _ (by omega) (by norm_num)]
      have h := andHi (n := nr) (s := 4) (t := 57) (by norm_num; omega)
      norm_num at h
      rw [h]
    have hsi2 : st2.data.regs.get64 .rsi = BitVec.ofNat 64 (2 * (16 * (nr / 16))) := by
      rw [hm2.regs _ _ hsi]
      show BinOp.apply .and .W64 (BinOp.apply .add .W64 (st1.data.regs.get64 .r9) (st1.data.regs.get64 .r9)) (BitVec.ofNat 64 18446744073709551584) = _
      rw [I1.r9, add64n, and64 _ _ (by omega) (by norm_num)]
      have h := andHi (n := nr + nr) (s := 5) (t := 59) (by norm_num; omega)
      norm_num at h
      rw [h]
      congr 1
      omega
    have hdi2 : st2.data.regs.get64 .rdi = c.buf + BitVec.ofNat 64 (8 * T) + BitVec.ofNat 64 96 := by
      rw [hm2.regs _ _ hdi]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 120) (BinOp.apply .add .W64 ((En c st1.data []).load 0 8 8) (BinOp.apply .mul .W64 (st1.data.regs.get64 .r10) (BitVec.ofNat 64 8))) = _
      have e10 : st1.data.regs.get64 .r10 = BitVec.ofNat 64 (T - 3) := by rw [← I1.r10, Nat.add_sub_cancel_left, ofNat_toNat']
      have h3 := I1.r10
      rw [load_frm, I1.buf, ofNat_toNat', e10, mul64, add64, add64, BitVec.add_comm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      omega
    refine Now.copy16 S hp W (M := 16 * (nr / 16)) (by omega) (nr / 16 - 1) 0 st2 (by omega) I2 hpc2 hdi2 (hm2.regs _ _ h8) hsi2 fun st3 hpc3 I3 hk3 ↦ ?_
    have hcx3 := (hk3 .rcx (by simp)).trans hcx2
    have hax3 := (hk3 .rax (by simp)).trans ((hks2 .rax (by simp)).trans hax1)
    have hdx3 := (hk3 .rdx (by simp)).trans ((hks2 .rdx (by simp)).trans hdx1)
    have sub : ∀ r ∈ copyRegs, r ∈ vRegs := fun r hr ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    refine I3.now.runW S hp v414 rfl (by decide) noWrites (I3.now.wf0 S) I3.now.start0 hpc3 fun st4 S4 x ⟨e', hk4⟩ N4 hs4 hm4 hpc4 ↦ ?_
    subst e'
    have hks4 := keepB_reg hk4 I3.now.start0 hm4
    have I4 := I3.keep hfit (by omega) N4 (noWrite_same hs4) fun r hr ↦ hks4 r (sub r hr)
    have hcond4 : (SBool.cmp .eq .W64 (.reg .r9) (.reg .rcx)).eval (En c st3.data []) = decide (nr = 16 * (nr / 16)) := by
      show CmpOp.apply .eq .W64 (st3.data.regs.get64 .r9) (st3.data.regs.get64 .rcx) = _
      rw [I3.r9, hcx3, eq64]
      exact decide_eq_decide.mpr (ofNat64_inj (by omega) (by omega))
    simp only [PcOk, hcond4] at hpc4
    by_cases h0 : nr = 16 * (nr / 16)
    · rw [decide_eq_true h0, ite_eq_left rfl] at hpc4
      rw [← h0] at I4
      exact cont st4 (hpc4.trans (ec_label hp vLabels.2.2.2)) I4
    rw [decide_eq_false h0, ite_eq_right (by decide)] at hpc4
    refine N4.runW S hp v416 rfl (by decide) noWrites (N4.wf0 S) N4.start0 hpc4 fun st5 S5 x ⟨e', hk5⟩ N5 hs5 hm5 hpc5 ↦ ?_
    subst e'
    have hks5 := keepB_reg hk5 N4.start0 hm5
    have I5 := I4.keep hfit (by omega) N5 (noWrite_same hs5) fun r hr ↦ hks5 r (sub r hr)
    have hcx5 := (hks5 .rcx (by simp)).trans ((hks4 .rcx (by simp)).trans hcx3)
    have hax5 := (hks5 .rax (by simp)).trans ((hks4 .rax (by simp)).trans hax3)
    have hdx5 := (hks5 .rdx (by simp)).trans ((hks4 .rdx (by simp)).trans hdx3)
    simp only [PcOk] at hpc5
    by_cases h12 : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r9) (.lit 12)) (.lit 0)).eval (En c st4.data []) = true
    · rw [ite_eq_left h12] at hpc5
      exact Now.copyTail S hp W (by omega) (by omega) I5 (hpc5.trans (ec_label hp cLabels.2.1)) hax5 hcx5 cont
    · rw [ite_eq_right h12] at hpc5
      have hge : 4 ≤ nr % 16 := by
        by_contra hlt
        refine h12 ?_
        show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st4.data.regs.get64 .r9) (BitVec.ofNat 64 12)) (BitVec.ofNat 64 0) = true
        rw [I4.r9]
        have h := low8_12 (n := nr) (by omega)
        have e : (BitVec.setWidth 8 (BitVec.ofNat 64 nr) &&& BitVec.setWidth 8 (BitVec.ofNat 64 12)) = 0#8 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, toNat_ofNat64 (by omega), toNat_ofNat64 (by decide)]
          exact h
        show (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 nr) &&& BitVec.setWidth 8 (BitVec.ofNat 64 12))) == BitVec.setWidth 8 (BitVec.ofNat 64 0)) = true
        rw [e]
        rfl
      exact Now.copyRest S hp W (by omega) (by omega) I5 hpc5 hax5 hcx5 hdx5 cont
  · simp only [h16, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    refine N1.runW S hp v391 rfl (by decide) noWrites (N1.wf0 S) N1.start0 hpc1 fun st2 S2 x ⟨e', hcx, hk2⟩ N2 hs2 hm2 hpc2 ↦ ?_
    subst e'
    have hks2 := keepB_reg hk2 N1.start0 hm2
    have I2 := I1.keep hfit (by omega) N2 (noWrite_same hs2) fun r hr ↦ hks2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    exact Now.copyRest S hp W rfl (by omega) I2 (hpc2.trans (ec_label hp cLabels.2.2.2.2.2.2.2.2.1)) ((hks2 .rax (by simp)).trans hax1) (hm2.regs _ _ hcx) ((hks2 .rdx (by simp)).trans hdx1) cont

/-- **All the reads** (297 to 352): then the buffer has all the words, and R14 the reads' buffer. -/
theorem Now.reads (S : Start c σ1 m1 all (Xw c)) (hp : Placed ec k) {len : Nat} (W : ReadsIn c m1.dmem all ub nr ucap (3 + 3 * len) w) (hub : wordOf m1.dmem (c.base + BitVec.ofNat 64 400) 8 = ub.toNat) (N : Now c σ1 m1 all (Xw c) [] σ st.data)
    (hpc : st.pc = Host.addrOf (k + 297)) (hbw : Bw c st.data.dmem w (3 + 3 * len)) (hown : Own3 c st.data.dmem (3 * len) nr)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 352) → Now c σ1 m1 all (Xw c) [] σ st'.data → Bw c st'.data.dmem w (3 + 3 * len + nr) → st'.data.regs.get64 .r14 = ub → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have hcap := hc.width
  have hfit := W.fit
  have l24 : (En c st.data []).load 0 24 8 = BitVec.ofNat 64 nr := by rw [load_frm, hown.num]
  refine N.runW S hp v297 rfl (by decide) noWrites (N.wf0 S) N.start0 hpc fun st1 S' x ⟨e', h9, h10, h14⟩ N1 hs1 hm1 hpc1 ↦ ?_
  subst e'
  have hs1 := noWrite_same hs1
  have hown1 := hown.keep hs1 fun _ _ _ h ↦ h
  have I1 : CopyAt c σ1 m1 all ub nr (3 + 3 * len) w σ 0 st1.data := by
    refine ⟨N1, hbw.keep (by omega) fun q _ ↦ hs1 q fun h ↦ h, hown1.buf, (hm1.regs _ _ h9).trans l24, ?_, ?_⟩
    · rw [hm1.regs _ _ h10]
      show 3 + ((En c st.data []).load 0 16 8).toNat = _
      rw [load_frm, hown.mid, toNat_ofNat64 (by omega)]
    · rw [hm1.regs _ _ h14]
      show (En c st.data []).load 0 400 8 = _
      rw [N.xwLoad S _ (by omega), hub, ofNat_toNat']
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 24 8)) (.lit 0)).eval (En c st.data []) = decide (nr = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((En c st.data []).load 0 24 8) ((En c st.data []).load 0 24 8)) (BitVec.ofNat 64 0) = _
    rw [l24, and_self_eq0, toNat_ofNat64 (by omega)]
  simp only [PcOk, hcond] at hpc1
  by_cases hz : nr = 0
  · rw [decide_eq_true hz, ite_eq_left rfl] at hpc1
    exact cont st1 (hpc1.trans (ec_label hp vLabels.2.2.2)) N1 (by rw [hz]; exact I1.bw) I1.r14
  rw [decide_eq_false hz, ite_eq_right (by decide)] at hpc1
  have fin : ∀ st', st'.pc = Host.addrOf (k + 352) → CopyAt c σ1 m1 all ub nr (3 + 3 * len) w σ nr st'.data → Eventually (step1 Host.exe) R st' := fun st' h1 h2 ↦ cont st' h1 h2.now h2.bw h2.r14
  refine N1.runW S hp v303 rfl (by decide) noWrites (N1.wf0 S) N1.start0 hpc1 fun st2 S2 x ⟨e', hax, hk2⟩ N2 hs2 hm2 hpc2 ↦ ?_
  subst e'
  have hks2 := keepB_reg hk2 N1.start0 hm2
  have I2 := I1.keep hfit (by omega) N2 (noWrite_same hs2) fun r hr ↦ hks2 r hr
  have hax2 : st2.data.regs.get64 .rax = c.buf + BitVec.ofNat 64 (8 * (3 + 3 * len)) := by
    rw [hm2.regs _ _ hax]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 ((En c st1.data []).load 0 8 8) (BinOp.apply .mul .W64 (st1.data.regs.get64 .r10) (BitVec.ofNat 64 8))) = _
    have e10 : st1.data.regs.get64 .r10 = BitVec.ofNat 64 (3 * len) := by rw [show 3 * len = 3 + 3 * len - 3 by omega, ← I1.r10, Nat.add_sub_cancel_left, ofNat_toNat']
    rw [load_frm, I1.buf, ofNat_toNat', e10, mul64, add64, add64, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  -- The scalar copy from the first read (317).
  have scalar : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 317) → CopyAt c σ1 m1 all ub nr (3 + 3 * len) w σ 0 st'.data → st'.data.regs.get64 .rax = c.buf + BitVec.ofNat 64 (8 * (3 + 3 * len)) → Eventually (step1 Host.exe) R st' := fun st' hpc' I' hax' ↦ by
    refine I'.now.runW S hp v317 rfl (by decide) noWrites (I'.now.wf0 S) I'.now.start0 hpc' fun st3 S3 x ⟨e', hcx, hk3⟩ N3 hs3 hm3 hpc3 ↦ ?_
    subst e'
    have hks3 := keepB_reg hk3 I'.now.start0 hm3
    exact Now.copyTail S hp W (by omega) rfl (I'.keep hfit (by omega) N3 (noWrite_same hs3) fun r hr ↦ hks3 r (List.mem_cons_of_mem _ hr)) hpc3 ((hks3 .rax (by simp)).trans hax') (hm3.regs _ _ hcx) fin
  have hcond2 : (SBool.cmp .ult .W64 (.reg .r9) (.lit 4)).eval (En c st1.data []) = decide (nr < 4) := by
    show CmpOp.apply .ult .W64 (st1.data.regs.get64 .r9) (BitVec.ofNat 64 4) = _
    rw [I1.r9, ult64, toNat_ofNat64 (by omega), toNat_ofNat64 (by decide)]
  simp only [PcOk, hcond2] at hpc2
  by_cases h4 : nr < 4
  · rw [decide_eq_true h4, ite_eq_left rfl] at hpc2
    exact scalar st2 (hpc2.trans (ec_label hp cLabels.1)) I2 hax2
  rw [decide_eq_false h4, ite_eq_right (by decide)] at hpc2
  refine N2.runW S hp v308 rfl (by decide) noWrites (N2.wf0 S) N2.start0 hpc2 fun st3 S3 x ⟨e', hk3⟩ N3 hs3 hm3 hpc3 ↦ ?_
  subst e'
  have hks3 := keepB_reg hk3 N2.start0 hm3
  have I3 := I2.keep hfit (by omega) N3 (noWrite_same hs3) fun r hr ↦ hks3 r (List.mem_cons_of_mem _ hr)
  have hax3 := (hks3 .rax (by simp)).trans hax2
  simp only [PcOk] at hpc3
  split at hpc3
  · exact Now.copyVec S hp W (by omega) I3 (hpc3.trans (ec_label hp cLabels.2.2.2.2.2.1)) hax3 fin
  refine N3.runW S hp v311 rfl (by decide) noWrites (N3.wf0 S) N3.start0 hpc3 fun st4 S4 x ⟨⟨b, e'⟩, hk4⟩ N4 hs4 hm4 hpc4 ↦ ?_
  subst e'
  have hks4 := keepB_reg hk4 N3.start0 hm4
  have I4 := I3.keep hfit (by omega) N4 (noWrite_same hs4) fun r hr ↦ hks4 r (List.mem_cons_of_mem _ hr)
  have hax4 := (hks4 .rax (by simp)).trans hax3
  simp only [PcOk] at hpc4
  split at hpc4
  · exact Now.copyVec S hp W (by omega) I4 (hpc4.trans (ec_label hp cLabels.2.2.2.2.2.1)) hax4 fin
  · exact scalar st4 hpc4 I4 hax4

end

#guard_axioms Now.reads

end ProverX64V3Clmul.Shim.ExecuteExit
