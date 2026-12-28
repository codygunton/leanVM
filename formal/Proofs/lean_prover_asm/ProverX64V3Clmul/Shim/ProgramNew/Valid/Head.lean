module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.V0

/-!
# `Program::new`'s check: the loop's head and the jump

`head_step`: instruction `pc`'s slots `0` to `2` nonzero or its opcode word not `2^t` for `t ≤ 5`,
to `err`; else to the jump with the opcode's index `t`. The bounds checks pass and the panics'
blocks are not reached (`pc < n ≤ 2^30`).

`jt_step`: the jump through `.LJTI188_1` (`JumpTablesOk`, the table's bytes as at the entry) to
the arm of entry `t`, the check left there `restT t`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew
open ProverAsm.Bus.X64.Coarsen (envAt_vars)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- A ghost `16 n` equal to `pc < n`: never. -/
theorem eq_ofNat_ne {a b : Nat} (ha : a < 2 ^ 40) (hb : b < 2 ^ 40) (hne : a ≠ b) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
  rw [ofNat_eq_iff (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide))]
  exact hne

/-- A bounds check of `c n + pc` against `16 n`, either order: it passes. -/
theorem bound_add {n pc c : Nat} (hc : c < 16) (hpc : pc < n) (hn : n ≤ 2 ^ 30) :
    CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (c * n)) (BitVec.ofNat 64 pc))
        (BitVec.ofNat 64 (16 * n)) = true ∧
      CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 pc) (BitVec.ofNat 64 (c * n)))
        (BitVec.ofNat 64 (16 * n)) = true := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  exact ⟨bound_ok hc hpc hn, by rw [BitVec.add_comm]; exact bound_ok hc hpc hn⟩

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The encode loop's multiples of `n`: ghost `40 + i`. -/
theorem encG_mult {g : Nat → BitVec 64} (hG : EncG r g) {i : Nat} (hi : i < 16) (h8 : i ≠ 8) :
    g (40 + i) = BitVec.ofNat 64 (encMult.getD i 0 * r.prog.length) := by
  rw [hG.2.2.2.2.2.2.1 i hi h8, List.getD_eq_getElem _ _ hi]

/-- **A word of instruction `pc`** at a loop cut: the load of its region. -/
theorem load_at {c : Cut2} {pc : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hP : PLoop rt r pc g d) {i s ρ : Nat} (hi : i < 13) (hs : cols.getD i 0 = s) (hρ : 11 + i = ρ)
    (hrs : c.rs[11 + i]? = some (93 + i, 8)) :
    (c.envAt r.k g d).load ρ 0 8 = BitVec.ofNat 64 (word r.prog s pc) ∧
      word r.prog s pc < 2 ^ 64 := by
  subst hs hρ
  exact load_word hi hrs hP

/-- A word `== 0`. -/
theorem word_beq {c : Cut2} {pc : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hP : PLoop rt r pc g d) {i s ρ : Nat} (hi : i < 13) (hs : cols.getD i 0 = s)
    (hρ : 11 + i = ρ) (hrs : c.rs[11 + i]? = some (93 + i, 8)) :
    CmpOp.apply .eq .W64 ((c.envAt r.k g d).load ρ 0 8) (BitVec.ofNat 64 0) =
      decide (word r.prog s pc = 0) := by
  obtain ⟨hL, hlt⟩ := load_at hP hi hs hρ hrs
  rw [hL, ofNat_beq_zero hlt]

/-- A word the leaf found zero. -/
theorem word_zero {c : Cut2} {pc : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hP : PLoop rt r pc g d) {i s ρ : Nat} (hi : i < 13) (hs : cols.getD i 0 = s)
    (hρ : 11 + i = ρ) (hrs : c.rs[11 + i]? = some (93 + i, 8))
    (h : (!CmpOp.apply .eq .W64 ((c.envAt r.k g d).load ρ 0 8) (BitVec.ofNat 64 0)) = false) :
    word r.prog s pc = 0 := by
  rw [word_beq hP hi hs hρ hrs] at h
  simpa using h

/-- A word the leaf found nonzero. -/
theorem word_ne {c : Cut2} {pc : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hP : PLoop rt r pc g d) {i s ρ : Nat} (hi : i < 13) (hs : cols.getD i 0 = s)
    (hρ : 11 + i = ρ) (hrs : c.rs[11 + i]? = some (93 + i, 8))
    (h : (!CmpOp.apply .eq .W64 ((c.envAt r.k g d).load ρ 0 8) (BitVec.ofNat 64 0)) = true) :
    word r.prog s pc ≠ 0 := by
  rw [word_beq hP hi hs hρ hrs] at h
  simpa using h

/-- **The loop's facts across a leaf that writes the frame only.** -/
theorem ploop_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {pc : Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : r.At S c P g st)
    (h0 : c.rs[0]? = some (17, fsz + 8)) (hm : Match (c.envAt r.k g st.data) Sy st'.data)
    (hlim : writesWithin Sy [(0, 0, fsz)] = true) (hP : PLoop rt r pc g st.data) :
    PLoop rt r pc g st'.data :=
  ⟨pv0_leaf hr hS hA h0 hm hlim hP.1, hP.2⟩

/-- The loop's ghosts: `n`, `15 n`, `pc`, and the bounds' multiples. -/
structure LoopG (r : Run) (pc : Nat) (g : Nat → BitVec 64) : Prop where
  n0 : 0 < r.prog.length
  n30 : r.prog.length ≤ 2 ^ 30
  hpc : pc < r.prog.length
  g30 : g 30 = BitVec.ofNat 64 r.prog.length
  g40 : g 40 = BitVec.ofNat 64 (16 * r.prog.length)
  g80 : g 80 = BitVec.ofNat 64 pc
  g81 : g 81 = BitVec.ofNat 64 (15 * r.prog.length)
  mult : ∀ i < 16, i ≠ 8 → g (40 + i) = BitVec.ofNat 64 (encMult.getD i 0 * r.prog.length)

theorem PLoop.g {pc : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : PLoop rt r pc g d) :
    LoopG r pc g :=
  ⟨hP.1.2.1.1, hP.2.2.1, hP.2.2.2.1, hP.1.2.1.2.2.2.1, encG_mult hP.1.2.1 (i := 0) (by decide) (by decide),
    hP.2.2.2.2.1, hP.2.2.2.2.2.1, fun _ hi h8 => encG_mult hP.1.2.1 hi h8⟩

/-- **A bounds check at a loop leaf**: `g (40 + i) + pc < 16 n`, its failure a contradiction. -/
theorem LoopG.bound {pc : Nat} {g : Nat → BitVec 64} (h : LoopG r pc g) {i j : Nat}
    (hj : 40 + i = j) (hi : i < 16) (h8 : i ≠ 8) (hc : encMult.getD i 0 < 16) :
    CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g j) (g 80)) (g 40) = true ∧
      CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 80) (g j)) (g 40) = true := by
  subst hj
  rw [h.mult i hi h8, h.g80, h.g40]
  exact bound_add hc h.hpc h.n30

/-- The bound `15 n + pc < 16 n`. -/
theorem LoopG.bound81 {pc : Nat} {g : Nat → BitVec 64} (h : LoopG r pc g) :
    CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 81) (g 80)) (g 40) = true := by
  rw [h.g81, h.g80, h.g40]
  exact (bound_add (by decide) h.hpc h.n30).1

/-- **The head**: `err`, or the jump with the opcode's index. -/
theorem head_step (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S head (PLoop rt r pc) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S err (PErr rt r) st' ∨
      ∃ t g', r.At S jt (PJt rt r pc t) g' st') st := by
  have hP := hA.p
  have hL := hP.g
  have henc := hP.1.1
  have hcc : CheckCut head := ⟨rfl, by decide +kernel⟩
  have hpc' := hL.hpc
  have hn30 := hL.n30
  have h16 : r.prog.length * 16 ≠ pc ∧ 16 * r.prog.length ≠ pc ∧ 15 * r.prog.length ≠ pc := by
    have := hL.n0; omega
  have herr : ∀ {st' : MachineState} {Sy : SState},
      Match (head.envAt r.k g st.data) Sy st'.data → st'.pc = Host.addrOf (r.k + err.i) →
      edgeOk2 [] head err 11 Sy [(0, 0, fsz)] = true →
      asmValid (word r.prog · pc) = false →
      Eventually (step1 Host.exe) (fun st' ↦ r.In S err (PErr rt r) st' ∨
        ∃ t g', r.At S jt (PJt rt r pc t) g' st') st' :=
    fun hm hpc hok hv => .done _ (.inl (to_err hr hS hA hcc hP.1 hm hpc hok (by decide +kernel)
      (programNewE_err_pc henc hpc' hv)))
  have w0 := word_beq (c := head) hP (i := 0) (s := 0) (ρ := 11) (by decide) rfl rfl (loopCut_elem _ (by decide))
  have w1 := word_beq (c := head) hP (i := 1) (s := 1) (ρ := 12) (by decide) rfl rfl (loopCut_elem _ (by decide))
  have w2 := word_beq (c := head) hP (i := 2) (s := 2) (ρ := 13) (by decide) rfl rfl (loopCut_elem _ (by decide))
  obtain ⟨l3, w3lt⟩ := load_at (c := head) hP (i := 3) (s := 3) (ρ := 14) (by decide) rfl rfl (loopCut_elem _ (by decide))
  have hn64 : (BitVec.ofNat 64 (word r.prog 3 pc)).toNat = word r.prog 3 pc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w3lt]
  have e16 : CmpOp.apply .eq .W64 (g 40) (g 80) = false := by
    rw [hL.g40, hL.g80]; exact eq_ofNat_ne (by omega) (by omega) h16.2.1
  have e15 : CmpOp.apply .eq .W64 (g 81) (g 80) = false := by
    rw [hL.g81, hL.g80]; exact eq_ofNat_ne (by omega) (by omega) h16.2.2
  have b53 := (hL.bound (i := 13) (j := 53) rfl (by decide) (by decide) (by decide)).1
  have b41 := (hL.bound (i := 1) (j := 41) rfl (by decide) (by decide) (by decide)).2
  refine At2.walk hr.1 hA wHead (by simp [AllOf, Stop.RetOk]) ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `pc = 16 n`: the panic's block, never
    have c1 : CmpOp.apply .eq .W64 (g 40) (g 80) = true := hc.1
    rw [e16] at c1; cases c1
  · -- slot `0` nonzero
    have c1 : (!CmpOp.apply .eq .W64 ((head.envAt r.k g st.data).load 11 0 8)
      (BitVec.ofNat 64 0)) = true := hc.1
    rw [w0] at c1
    exact herr hm hpc eHe1 (asmValid_slot (s := 0) (by decide) (by simpa using c1))
  · have c1 : CmpOp.apply .eq .W64 (g 81) (g 80) = true := hc.1
    rw [e15] at c1; cases c1
  · have c1 : (!CmpOp.apply .eq .W64 ((head.envAt r.k g st.data).load 12 0 8)
      (BitVec.ofNat 64 0)) = true := hc.1
    rw [w1] at c1
    exact herr hm hpc eHe3 (asmValid_slot (s := 1) (by decide) (by simpa using c1))
  · have c1 : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 53) (g 80)) (g 40)) = true := hc.1
    rw [b53] at c1; cases c1
  · have c1 : (!CmpOp.apply .eq .W64 ((head.envAt r.k g st.data).load 13 0 8)
      (BitVec.ofNat 64 0)) = true := hc.1
    rw [w2] at c1
    exact herr hm hpc eHe5 (asmValid_slot (s := 2) (by decide) (by simpa using c1))
  · have c1 : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 80) (g 41)) (g 40)) = true := hc.1
    rw [b41] at c1; cases c1
  · -- the opcode word not a power of two
    have c1 : notPow2 ((head.envAt r.k g st.data).load 14 0 8) = true := hc.1
    rw [l3, notPow2_eq, hn64] at c1
    exact herr hm hpc eHe7 (asmValid_notPow (by simpa using c1))
  · -- the opcode's index above `5`
    have c1 : ctzBig ((head.envAt r.k g st.data).load 14 0 8) = true := hc.1
    have c2 : notPow2 ((head.envAt r.k g st.data).load 14 0 8) = false := hc.2.1
    rw [l3, notPow2_eq, hn64] at c2
    have hp : (word r.prog 3 pc).isPowerOfTwo := by simpa using c2
    have hx := eq_two_pow_log2 hp
    rw [l3, ctzBig_pow (hn64.trans hx)] at c1
    refine herr hm hpc eHe8 ?_
    rw [asmValid_pow (v := (word r.prog · pc)) (word_zero hP (i := 0) (s := 0) (ρ := 11) (by decide) rfl rfl (loopCut_elem _ (by decide))
        hc.2.2.2.2.2.2.2.1)
      (word_zero hP (i := 1) (s := 1) (ρ := 12) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.2.2.2.2.2.1)
      (word_zero hP (i := 2) (s := 2) (ρ := 13) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.2.2.2.1) hx]
    have h5 : ¬(word r.prog 3 pc).log2 < 6 := by
      have : 5 < (word r.prog 3 pc).log2 := by simpa using c1
      omega
    generalize (word r.prog 3 pc).log2 = t at h5
    match t, h5 with
    | t + 6, _ => rfl
  · -- the jump through `.LJTI188_1`, the opcode's index `t` below `6`
    have c1 : ctzBig ((head.envAt r.k g st.data).load 14 0 8) = false := hc.1
    have c2 : notPow2 ((head.envAt r.k g st.data).load 14 0 8) = false := hc.2.1
    rw [l3, notPow2_eq, hn64] at c2
    have hp : (word r.prog 3 pc).isPowerOfTwo := by simpa using c2
    have hx := eq_two_pow_log2 hp
    rw [l3, ctzBig_pow (hn64.trans hx)] at c1
    have ht6 : (word r.prog 3 pc).log2 < 6 := by
      have : (word r.prog 3 pc).log2 ≤ 5 := by simpa using c1
      omega
    have z0 := word_zero hP (i := 0) (s := 0) (ρ := 11) (by decide) rfl rfl (loopCut_elem _ (by decide))
      hc.2.2.2.2.2.2.2.1
    have z1 := word_zero hP (i := 1) (s := 1) (ρ := 12) (by decide) rfl rfl (loopCut_elem _ (by decide))
      hc.2.2.2.2.2.1
    have z2 := word_zero hP (i := 2) (s := 2) (ρ := 13) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.2.2.2.1
    have hok := eHj
    have hP1 := ploop_leaf hr hS hA rfl hm (writes_of_edgeOk2 hok) hP
    have hlow : ∀ j < 106, gOf σJt (head.envAt r.k g st.data) j = g j := fun j hj =>
      gOf_off (lookup_none fun q hq => by
        simp only [σJt, List.mem_singleton] at hq
        subst hq
        exact Nat.ne_of_lt hj)
    have hP' := PLoop.congr hlow hP1
    have h106 : gOf σJt (head.envAt r.k g st.data) 106 =
        BitVec.ofNat 64 (word r.prog 3 pc).log2 := by
      show UnOp.apply .ctz .W64 ((head.envAt r.k g st.data).load 14 0 8) = _
      rw [l3]
      exact ctz_pow (hn64.trans hx)
    refine .done _ (.inr ⟨_, _, hA.next (B := jt) hm hpc (σ := σJt) (p := 24) (lim := [(0, 0, fsz)])
      hok (fresh2_none (by decide)) (alias_loop hP') (fun q hq => ?_)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ⟨hP', ht6, h106, z0, z1, z2, hx⟩⟩)
    rw [show jt.bounds = [(.var 106, 6)] from rfl, List.mem_singleton] at hq
    subst hq
    show (gOf σJt (head.envAt r.k g st.data) 106).toNat < 6
    rw [h106, ofNat_lt (by omega)]
    exact ht6

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
